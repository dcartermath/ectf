module

public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.RelClasses
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Pi

/-! Proofs of the finite existentially complete clique-free graph theorems. -/

namespace ECCF

/-- A graph is `k`-existentially complete triangle-free if it is triangle-free and,
for every pair of disjoint vertex sets `A` and `B` with `A` a stable set and
`|A| + |B| ≤ k`, there is a vertex outside `A ∪ B` that is complete to `A`
and anticomplete to `B`. -/
@[expose] public def IsKECTF {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.CliqueFree 3 ∧
    ∀ A B : Finset V,
      Disjoint A B →
      G.IsIndepSet (A : Set V) →
      A.card + B.card ≤ k →
      ∃ v : V, v ∉ A ∧ v ∉ B ∧
        (∀ a ∈ A, G.Adj v a) ∧ (∀ b ∈ B, ¬ G.Adj v b)

/-- A graph `G` is `(k, t)`-existentially complete clique-free if it is `K_t`-free
and, for every pair of disjoint vertex sets `A` and `B` with `G[A]` being
`K_{t-1}`-free and `|A| + |B| ≤ k`, there is a vertex outside `A ∪ B`
that is complete to `A` and anticomplete to `B`. -/
@[expose] public def IsKTECCF {V : Type*} (G : SimpleGraph V) (k t : ℕ) : Prop :=
  G.CliqueFree t ∧
    ∀ A B : Finset V,
      Disjoint A B →
      (G.induce (A : Set V)).CliqueFree (t - 1) →
      A.card + B.card ≤ k →
      ∃ v : V, v ∉ A ∧ v ∉ B ∧
        (∀ a ∈ A, G.Adj v a) ∧ (∀ b ∈ B, ¬ G.Adj v b)

end ECCF

namespace ECCF.Proofs

open SimpleGraph

private theorem exists_eccf_one (k : ℕ) :
    ∃ n, ∃ G : SimpleGraph (Fin n), IsKTECCF G k 1 := by
  refine ⟨0, ⊥, cliqueFree_one.mpr inferInstance, ?_⟩
  intro A B _ hA _
  exact (not_cliqueFree_zero hA).elim

private theorem exists_eccf_two (k : ℕ) :
    ∃ n, ∃ G : SimpleGraph (Fin n), IsKTECCF G k 2 := by
  classical
  refine ⟨k + 1, ⊥, cliqueFree_two.mpr rfl, ?_⟩
  intro A B _ hA hcard
  have hempty : IsEmpty ↥(A : Set (Fin (k + 1))) := cliqueFree_one.mp hA
  have hnone (v : Fin (k + 1)) : v ∉ A := fun hv => hempty.false ⟨v, hv⟩
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show B.card < (Finset.univ : Finset (Fin (k + 1))).card by
      simpa using (show B.card < k + 1 by omega))
  exact ⟨v, hnone v, hv, fun a ha => (hnone a ha).elim, fun _ _ => by simp⟩

private theorem path_four_cliqueFree : (pathGraph 4).CliqueFree 3 := by
  unfold CliqueFree
  decide +kernel

private theorem path_four_extension :
    ∀ A B : Finset (Fin 4), A.card + B.card ≤ 1 →
      ∃ v : Fin 4, v ∉ A ∧ v ∉ B ∧
        (∀ a ∈ A, (pathGraph 4).Adj v a) ∧
        (∀ b ∈ B, ¬ (pathGraph 4).Adj v b) := by
  decide +kernel

private theorem exists_eccf_path {t : ℕ} (ht : 3 ≤ t) :
    ∃ n, ∃ G : SimpleGraph (Fin n), IsKTECCF G 1 t := by
  exact ⟨4, pathGraph 4, path_four_cliqueFree.mono ht, fun A B _ _ => path_four_extension A B⟩

open scoped BigOperators

private def IsDifferenceCover {W : Type*} [Sub W] (D : Set W) : Prop :=
  ∀ w : W, ∃ d ∈ D, ∃ e ∈ D, d - e = w

/-- The sumset with exactly `n` summands from `D`. -/
private def InSumset {W : Type*} [AddMonoid W] (D : Set W) (n : ℕ) (w : W) : Prop :=
  ∃ l : List W, l.length = n ∧ (∀ d ∈ l, d ∈ D) ∧ l.sum = w

/-- The union of the sumsets with one through `n` summands. -/
private def InSum {W : Type*} [AddMonoid W] (D : Set W) (n : ℕ) (w : W) : Prop :=
  ∃ j, 0 < j ∧ j ≤ n ∧ InSumset D j w

private theorem InSumset.add {W : Type*} [AddMonoid W] {D : Set W}
    {m n : ℕ} {u v : W} (hu : InSumset D m u) (hv : InSumset D n v) :
    InSumset D (m + n) (u + v) := by
  obtain ⟨s, hs, hsD, rfl⟩ := hu
  obtain ⟨t, ht, htD, rfl⟩ := hv
  refine ⟨s ++ t, by simp [hs, ht], ?_, List.sum_append⟩
  intro d hd
  exact (List.mem_append.mp hd).elim (hsD d) (htD d)

private theorem InSum.add {W : Type*} [AddMonoid W] {D : Set W}
    {m n : ℕ} {u v : W} (hu : InSum D m u) (hv : InSum D n v) :
    InSum D (m + n) (u + v) := by
  obtain ⟨i, hi, him, hu⟩ := hu
  obtain ⟨j, hj, hjn, hv⟩ := hv
  exact ⟨i + j, by omega, by omega, hu.add hv⟩

private theorem inSumset_one {W : Type*} [AddMonoid W] {D : Set W} {d : W}
    (hd : d ∈ D) : InSumset D 1 d :=
  ⟨[d], rfl, by simpa using hd, by simp⟩

private theorem common_predecessor_pair {W : Type*} [AddCommGroup W] {D : Set W}
    (hD : IsDifferenceCover D) (a b : W) :
    ∃ w, w - a ∈ D ∧ w - b ∈ D := by
  obtain ⟨d, hd, e, he, hde⟩ := hD (b - a)
  refine ⟨a + d, by simpa using hd, ?_⟩
  have hd' : d = b - a + e := sub_eq_iff_eq_add.mp hde
  have heq : a + d - b = e := by
    rw [hd']
    abel
  simpa only [heq] using he

/-- The root label of a binary tree is a common predecessor of its leaf labels. -/
private theorem common_predecessor_tree {W : Type*} [AddCommGroup W] {D : Set W}
    (hD : IsDifferenceCover D) (h : ℕ) (l : List W) (hl : l.length ≤ 2 ^ h) :
    ∃ w, ∀ s ∈ l, InSumset D h (w - s) := by
  induction h generalizing l with
  | zero =>
    cases l with
    | nil => exact ⟨0, by simp⟩
    | cons s l =>
      have hempty : l = [] := List.length_eq_zero_iff.mp (by simpa using hl)
      subst l
      exact ⟨s, by simp [InSumset]⟩
  | succ h ih =>
    obtain ⟨a, ha⟩ := ih (l.take (2 ^ h)) (by simp)
    obtain ⟨b, hb⟩ := ih (l.drop (2 ^ h)) (by
      rw [List.length_drop]
      rw [pow_succ] at hl
      omega)
    obtain ⟨w, hwa, hwb⟩ := common_predecessor_pair hD a b
    refine ⟨w, fun s hs => ?_⟩
    have extend (u : W) (hwu : w - u ∈ D) (hus : InSumset D h (u - s)) :
        InSumset D (h + 1) (w - s) := by
      simpa only [show u - s + (w - u) = w - s by abel]
        using hus.add (inSumset_one hwu)
    rw [← List.take_append_drop (2 ^ h) l, List.mem_append] at hs
    exact hs.elim (fun hmem => extend a hwa (ha s hmem)) (fun hmem => extend b hwb (hb s hmem))

/-- Proposition 2.6. A common predecessor for the types represented in a list. -/
private theorem common_predecessor {W : Type*} [AddCommGroup W] {D : Set W}
    (hD : IsDifferenceCover D) {k : ℕ} (hk : 2 ≤ k) (l : List W) (hl : l.length ≤ k) :
    ∃ w, ∀ s ∈ l, InSum D (Nat.clog 2 k) (w - s) := by
  have hpos : 0 < Nat.clog 2 k := Nat.clog_pos (by decide) hk
  obtain ⟨w, hw⟩ := common_predecessor_tree hD (Nat.clog 2 k) l
    (hl.trans (Nat.le_pow_clog (by decide) k))
  exact ⟨w, fun s hs => ⟨Nat.clog 2 k, hpos, le_rfl, hw s hs⟩⟩

/-- A copy of the transitive tournament, with its vertices numbered in arc order. -/
private def IsTransitiveTournament {V : Type*} (E : V → V → Prop) {n : ℕ}
    (v : Fin n → V) : Prop :=
  ∀ i j, i < j → E (v i) (v j)

private theorem tournament_of_clique {V : Type*} {E : V → V → Prop}
    (hloop : ∀ v, ¬ E v v) (hopp : ∀ u v, E u v → ¬ E v u)
    (htri : ∀ u v w, E u v → E v w → ¬ E w u)
    {S : Finset V} {n : ℕ} (hS : S.card = n)
    (hcomplete : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → E u v ∨ E v u) :
    ∃ v : Fin n → ↥S, IsTransitiveTournament E (fun i => (v i).val) := by
  classical
  let r (u v : ↥S) := E u.val v.val
  let _ : IsStrictTotalOrder ↥S r :=
    { irrefl := fun u => hloop u.val
      trans := fun u v w huv hvw => by
        have hne : u.val ≠ w.val := fun he => hopp _ _ huv (he.symm ▸ hvw)
        exact (hcomplete u.val u.property w.val w.property hne).resolve_right
          (htri _ _ _ huv hvw)
      trichotomous := fun u v huv hvu => by
        by_contra he
        have hne : u.val ≠ v.val := fun hv => he (Subtype.ext hv)
        exact (hcomplete u.val u.property v.val v.property hne).elim huv hvu }
  let _ : LinearOrder ↥S := linearOrderOfSTO r
  let e := Fintype.orderIsoFinOfCardEq ↥S (by simpa using hS)
  exact ⟨e, fun i j hij => e.strictMono hij⟩

private inductive Position (k N : ℕ)
  | type
  | color
  | index (slot : Fin k) (query : Fin (N + 2))
  | value (slot : Fin k) (query : Fin (N + 2))
  deriving DecidableEq, Fintype

private inductive Symbol (W : Type) (k N C : ℕ)
  | sentinel
  | position (x : Position k N)
  | type (τ : W)
  | color (c : Fin C)
  deriving Fintype

private abbrev Label (W : Type) (k N C : ℕ) := Position k N → Symbol W k N C

private def ValidSlot {W : Type} {k N C : ℕ} (R : W → W → Prop)
    (u : Label W k N C) (τ : W) (i : Fin k) : Prop :=
  u (.index i 0) = .position .type ∧
  u (.index i 1) = .position .color ∧
  (∃ τ', R τ τ' ∧ u (.value i 0) = .type τ') ∧
  ∀ j, u (.index i j) = .sentinel ∨ ∃ x, u (.index i j) = .position x

private abbrev RawVertex {W : Type} (R : W → W → Prop) (k N C : ℕ) :=
  {u : Label W k N C // ∃ (τ : W) (c : Fin C),
    u .type = .type τ ∧ u .color = .color c ∧ ∀ i, ValidSlot R u τ i}

namespace RawVertex

variable {W : Type} {R : W → W → Prop} {k N C s : ℕ}

private noncomputable def τ (u : RawVertex R k N C) : W := u.property.choose

private theorem type_eq (u : RawVertex R k N C) : u.val .type = .type (τ u) :=
  u.property.choose_spec.choose_spec.1

private noncomputable def color (u : RawVertex R k N C) : Fin C :=
  u.property.choose_spec.choose

private theorem color_eq (u : RawVertex R k N C) : u.val .color = .color (color u) :=
  u.property.choose_spec.choose_spec.2.1

private theorem validSlot (u : RawVertex R k N C) (i : Fin k) : ValidSlot R u.val (τ u) i :=
  u.property.choose_spec.choose_spec.2.2 i

/-- Condition (*) from Section 2.2 for one slot. -/
private def Passes (u : RawVertex R k N C) (i : Fin k) (v : RawVertex R k N C) : Prop :=
  ∀ j x, u.val (.index i j) = .position x → v.val x = u.val (.value i j)

private def Arc (u v : RawVertex R k N C) : Prop := ∃ i, Passes u i v

private theorem passes_type {u v : RawVertex R k N C} {i : Fin k}
    (h : Passes u i v) : R (τ u) (τ v) := by
  obtain ⟨τ', hR, he⟩ := (validSlot u i).2.2.1
  have hval := h 0 .type (validSlot u i).1
  rw [type_eq, he] at hval
  exact (Symbol.type.inj hval).symm ▸ hR

private theorem arc_type {u v : RawVertex R k N C} (h : Arc u v) : R (τ u) (τ v) :=
  passes_type h.choose_spec

private theorem passes_color {u v : RawVertex R k N C} {i : Fin k}
    (h : Passes u i v) : u.val (.value i 1) = .color (color v) :=
  (h 1 .color (validSlot u i).2.1).symm.trans (color_eq v)

/-- Retain the vertices that are not the source of a transitive tournament of order `s + 1`. -/
private abbrev Vertex (R : W → W → Prop) (k N C s : ℕ) :=
  {u : RawVertex R k N C // ¬ ∃ v : Fin s → RawVertex R k N C,
    (∀ j, Arc u (v j)) ∧ IsTransitiveTournament Arc v}

private def graph (hloop : ∀ w, ¬ R w w) : SimpleGraph (Vertex R k N C s) where
  Adj u v := Arc u.val v.val ∨ Arc v.val u.val
  symm.symm _ _ := Or.symm
  loopless.irrefl _ h := hloop _ (arc_type (h.elim id id))

/-- Corollary 2.5. The underlying graph is clique-free. -/
private theorem graph_cliqueFree
    (hloop : ∀ w, ¬ R w w) (hopp : ∀ u v, R u v → ¬ R v u)
    (htri : ∀ u v w, R u v → R v w → ¬ R w u) :
    (graph (k := k) (N := N) (C := C) (s := s) hloop).CliqueFree (s + 1) := by
  classical
  intro S hS
  let E (a b : Vertex R k N C s) := Arc a.val b.val
  obtain ⟨e, he⟩ := tournament_of_clique
    (fun u h => hloop _ (arc_type (show E u u from h)))
    (fun u v huv hvu => hopp _ _ (arc_type (show E u v from huv)) (arc_type (show E v u from hvu)))
    (fun u v w huv hvw hwu => htri _ _ _
      (arc_type (show E u v from huv)) (arc_type (show E v w from hvw))
      (arc_type (show E w u from hwu)))
    hS.card_eq (fun _ hu _ hv hne => hS.isClique hu hv hne)
  apply (e 0).val.property
  refine ⟨fun i => (e i.succ).val.val, ?_, ?_⟩
  · intro i
    exact he 0 i.succ (Fin.succ_pos _)
  · intro i j hij
    exact he i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)

/-- Positions whose symbols must agree with the label of a specified vertex. -/
private def Agrees (u : RawVertex R k N C) (P : Finset (Position k N))
    (v : RawVertex R k N C) : Prop :=
  ∀ x ∈ P, v.val x = u.val x

/-- Choose the queries that distinguish the specified vertices and preserve missing arcs. -/
private theorem choose_queries (A B : Finset (Vertex R k N C s))
    (hdis : Disjoint A B) (hcard : A.card + B.card ≤ k) (hN : k - 1 + 3 * k * (k - 1) ≤ N) :
    ∃ P : Vertex R k N C s → Finset (Position k N),
      (∀ a ∈ A, (P a).card ≤ N) ∧
      (∀ a ∈ A, ∀ b ∈ B, ¬ Agrees a.val (P a) b.val) ∧
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ Arc a.val b.val →
        ∀ u v : RawVertex R k N C, Agrees a.val (P a) u → Agrees b.val (P b) v → ¬ Arc u v) := by
  classical
  let Fail (a b : Vertex R k N C s) (z : Fin k) (j : Fin (N + 2) × Position k N) :=
    a.val.val (.index z j.1) = .position j.2 ∧
      b.val.val j.2 ≠ a.val.val (.value z j.1)
  let failed (a b : Vertex R k N C s) (z : Fin k) :=
    if h : ∃ j, Fail a b z j then h.choose else (0, .type)
  have hfailed {a b : Vertex R k N C s} (h : ¬ Arc a.val b.val) (z : Fin k) :
      Fail a b z (failed a b z) := by
    have hex : ∃ j, Fail a b z j := by
      by_contra hn
      apply h
      refine ⟨z, fun j x hj => ?_⟩
      by_contra hn'
      exact hn ⟨(j, x), hj, hn'⟩
    simpa only [failed, dite_eq_left hex] using hex.choose_spec
  let diff (a b : Vertex R k N C s) : Position k N :=
    if h : ∃ q, a.val.val q ≠ b.val.val q then h.choose else .type
  have hdiff {a b : Vertex R k N C s} (hne : a ≠ b) :
      a.val.val (diff a b) ≠ b.val.val (diff a b) := by
    have hex : ∃ q, a.val.val q ≠ b.val.val q := by
      by_contra hn
      apply hne
      apply Subtype.ext
      apply Subtype.ext
      funext q
      by_contra hq
      exact hn ⟨q, hq⟩
    simpa only [diff, dite_eq_left hex] using hex.choose_spec
  let outgoing (a b : Vertex R k N C s) (z : Fin k) : Finset (Position k N) :=
    {.index z (failed a b z).1, .value z (failed a b z).1}
  let incoming (a b : Vertex R k N C s) (z : Fin k) : Finset (Position k N) :=
    {(failed b a z).2}
  let slotQueries (a b : Vertex R k N C s) (z : Fin k) : Finset (Position k N) :=
    ((outgoing a b z).filter fun _ => ¬ Arc a.val b.val) ∪
      ((incoming a b z).filter fun _ => ¬ Arc b.val a.val)
  let pairQueries (a b : Vertex R k N C s) := Finset.univ.biUnion (slotQueries a b)
  let P (a : Vertex R k N C s) :=
    ((A.erase a ∪ B).image (diff a)) ∪ (A.erase a).biUnion (pairQueries a)
  have mem_pair {a b : Vertex R k N C s} (hb : b ∈ A) (hne : b ≠ a) (z : Fin k)
      {q : Position k N} (hq : q ∈ slotQueries a b z) : q ∈ P a :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨b, Finset.mem_erase.mpr ⟨hne, hb⟩, Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, hq⟩⟩)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro a ha
    have hdistinct : ((A.erase a ∪ B).image (diff a)).card ≤ k - 1 :=
      Finset.card_image_le.trans ((Finset.card_union_le _ _).trans (by
        rw [Finset.card_erase_of_mem ha]
        have := Finset.card_pos.mpr ⟨a, ha⟩
        omega))
    have hpair (b : Vertex R k N C s) : (pairQueries a b).card ≤ 3 * k := by
      suffices (pairQueries a b).card ≤ (Finset.univ : Finset (Fin k)).card * 3 by
        simpa [Nat.mul_comm] using this
      apply Finset.card_biUnion_le_card_mul
      intro z _
      have hOut : (outgoing a b z).card ≤ 2 := by
        simpa only [outgoing, Finset.card_singleton] using
          Finset.card_insert_le (.index z (failed a b z).1)
            ({.value z (failed a b z).1} : Finset (Position k N))
      have hIn : (incoming a b z).card ≤ 1 := by simp [incoming]
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add ((Finset.card_filter_le ..).trans hOut)
          ((Finset.card_filter_le ..).trans hIn))
    have hbound : ((A.erase a).biUnion (pairQueries a)).card ≤ 3 * k * (k - 1) := by
      calc
        _ ≤ (A.erase a).card * (3 * k) := Finset.card_biUnion_le_card_mul _ _ _ (fun b _ => hpair b)
        _ ≤ (k - 1) * (3 * k) := Nat.mul_le_mul_right _ (by
          rw [Finset.card_erase_of_mem ha]
          omega)
        _ = _ := Nat.mul_comm ..
    exact ((Finset.card_union_le _ _).trans (Nat.add_le_add hdistinct hbound)).trans hN
  · intro a ha b hb h
    have hne : a ≠ b := fun he => Finset.disjoint_left.mp hdis ha (he.symm ▸ hb)
    exact hdiff hne (h _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hb)))).symm
  · intro a ha b hb hne hab u v hu hv harc
    obtain ⟨z, hz⟩ := harc
    let j := (failed a b z).1
    let q := (failed a b z).2
    have hindex := hu (.index z j)
      (mem_pair hb (Ne.symm hne) z (by simp [slotQueries, outgoing, hab, j]))
    have hvalue := hu (.value z j)
      (mem_pair hb (Ne.symm hne) z (by simp [slotQueries, outgoing, hab, j]))
    have hread := hv q (mem_pair ha hne z (by simp [slotQueries, incoming, hab, q]))
    have hfail := hfailed hab z
    exact hfail.2 (hread.symm.trans ((hz j q (hindex.trans hfail.1)).trans hvalue))

private noncomputable def enumerate {X : Type} {n : ℕ} (S : Finset X) (i : Fin n) : Option S :=
  if h : i.val < S.card then some (S.equivFin.symm ⟨i.val, h⟩) else none

private theorem enumerate_hits {X : Type} {n : ℕ} {S : Finset X} (h : S.card ≤ n) (a : S) :
    ∃ i : Fin n, enumerate S i = some a := by
  refine ⟨⟨(S.equivFin a).val, (S.equivFin a).isLt.trans_le h⟩, ?_⟩
  simp only [enumerate, dite_eq_left (S.equivFin a).isLt]
  have he : (⟨(S.equivFin a).val, (S.equivFin a).isLt⟩ : Fin S.card) = S.equivFin a :=
    Fin.ext rfl
  exact (congrArg (fun j => some (S.equivFin.symm j)) he).trans
    (congrArg some (S.equivFin.symm_apply_apply a))

set_option maxHeartbeats 1800000 in
-- The slot and label expressions involve nested finite subtypes.
/-- Fill unused positions in a slot with sentinel queries. -/
private theorem label_for_extension {A : Finset (Vertex R k N C s)}
    (P : Vertex R k N C s → Finset (Position k N))
    (hA : A.card ≤ k) (hP : ∀ a ∈ A, (P a).card ≤ N)
    (w w' : W) (c : Fin C) (hdefault : R w w')
    (htargets : ∀ a ∈ A, R w (τ a.val)) :
    ∃ u : RawVertex R k N C, color u = c ∧
      ∀ v, Arc u v ↔ ∃ a ∈ A, τ v = τ a.val ∧ color v = color a.val ∧
        Agrees a.val (P a) v := by
  classical
  let atSlot (i : Fin k) := enumerate A i
  let target (i : Fin k) : W := ((atSlot i).map fun a => τ a.val.val).getD w'
  let targetColor (i : Fin k) : Symbol W k N C :=
    ((atSlot i).map fun a => Symbol.color (color a.val.val)).getD .sentinel
  let extra (i : Fin k) (j : Fin N) : Option (Position k N × Symbol W k N C) :=
    (atSlot i).bind fun a => (enumerate (P a.val) j).map fun q => (q.val, a.val.val.val q.val)
  let f : Label W k N C
    | .type => .type w
    | .color => .color c
    | .index i j => Fin.cases (.position .type) (Fin.cases (.position .color)
        (fun l => ((extra i l).map (fun q => Symbol.position q.1)).getD .sentinel)) j
    | .value i j => Fin.cases (.type (target i)) (Fin.cases (targetColor i)
        (fun l => ((extra i l).map Prod.snd).getD .sentinel)) j
  have htarget (i : Fin k) : R w (target i) := by
    cases hi : atSlot i with
    | none => simpa only [target, hi, Option.map_none, Option.getD_none] using hdefault
    | some a => simpa only [target, hi, Option.map_some, Option.getD_some] using
        htargets a.val a.property
  have hvalid (i : Fin k) : ValidSlot R f w i := by
    refine ⟨rfl, rfl, ⟨target i, htarget i, rfl⟩, ?_⟩
    refine Fin.cases (Or.inr ⟨.type, rfl⟩) (Fin.cases (Or.inr ⟨.color, rfl⟩) ?_)
    intro j
    cases h : extra i j with
    | none => exact Or.inl (by simp only [f, Fin.cases_succ, h, Option.map_none, Option.getD_none])
    | some q => exact Or.inr ⟨q.1, by
        simp only [f, Fin.cases_succ, h, Option.map_some, Option.getD_some]⟩
  let u : RawVertex R k N C := ⟨f, w, c, rfl, rfl, hvalid⟩
  have hcolor : color u = c := Symbol.color.inj ((color_eq u).symm.trans
    (show f .color = Symbol.color c from rfl))
  have active (i : Fin k) (a : A) (hi : atSlot i = some a) :
      f (.value i 0) = .type (τ a.val.val) ∧
      f (.value i 1) = .color (color a.val.val) := by
    constructor
    · change Symbol.type (target i) = _
      simp only [target, hi, Option.map_some, Option.getD_some]
    · change targetColor i = _
      simp only [targetColor, hi, Option.map_some, Option.getD_some]
  refine ⟨u, hcolor, fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨i, hi⟩
    have ht := hi 0 .type rfl
    have hc := hi 1 .color rfl
    change v.val .type = f (.value i 0) at ht
    change v.val .color = f (.value i 1) at hc
    cases he : atSlot i with
    | none =>
      rw [color_eq] at hc
      change Symbol.color (color v) = targetColor i at hc
      simp only [targetColor, he, Option.map_none, Option.getD_none, reduceCtorEq] at hc
    | some a =>
      obtain ⟨htype, hcol⟩ := active i a he
      refine ⟨a.val, a.property, Symbol.type.inj ((type_eq v).symm.trans (ht.trans htype)),
        Symbol.color.inj ((color_eq v).symm.trans (hc.trans hcol)), fun q hq => ?_⟩
      obtain ⟨j, hj⟩ := enumerate_hits (hP _ a.property) ⟨q, hq⟩
      have hq' : extra i j = some (q, a.val.val.val q) := by
        simp only [extra, he, hj, Option.bind_some, Option.map_some]
      exact (hi j.succ.succ q (by
        change f (.index i j.succ.succ) = _
        simp only [f, Fin.cases_succ, hq', Option.map_some, Option.getD_some])).trans
        (by
          change f (.value i j.succ.succ) = _
          simp only [f, Fin.cases_succ, hq', Option.map_some, Option.getD_some])
  · rintro ⟨a, ha, ht, hc, hq⟩
    obtain ⟨i, hi⟩ := enumerate_hits hA (⟨a, ha⟩ : A)
    change atSlot i = some ⟨a, ha⟩ at hi
    obtain ⟨htype, hcol⟩ := active i ⟨a, ha⟩ hi
    refine ⟨i, Fin.cases ?_ (Fin.cases ?_ ?_)⟩
    · intro x hx
      have he : Position.type = x := Symbol.position.inj hx
      subst x
      exact (type_eq v).trans ((congrArg Symbol.type ht).trans htype.symm)
    · intro x hx
      have he : Position.color = x := Symbol.position.inj hx
      subst x
      exact (color_eq v).trans ((congrArg Symbol.color hc).trans hcol.symm)
    · intro j x hx
      change f (.index i j.succ.succ) = _ at hx
      change v.val x = f (.value i j.succ.succ)
      cases hj : enumerate (P a) j with
      | none =>
        simp only [f, Fin.cases_succ, extra, hi, hj, Option.bind_some,
          Option.map_none, Option.getD_none, reduceCtorEq] at hx
      | some q =>
        have hpos : q.val = x := Symbol.position.inj (by
          simpa only [f, Fin.cases_succ, extra, hi, hj, Option.bind_some,
            Option.map_some, Option.getD_some] using hx)
        subst x
        simpa only [f, Fin.cases_succ, extra, hi, hj, Option.bind_some,
          Option.map_some, Option.getD_some] using hq q.val q.property

set_option maxHeartbeats 1200000 in
-- The slot and label expressions involve nested finite subtypes.
/-- The extension property from Theorem 2.7 for the underlying graph. -/
private theorem graph_extension
    (hloop : ∀ w, ¬ R w w)
    (hpred : ∀ l : List W, l.length ≤ k → ∃ w, ∀ v ∈ l, R w v)
    (hdefault : ∀ w, ∃ w', R w w')
    (hN : k - 1 + 3 * k * (k - 1) ≤ N) (hC : k + k * k < C)
    (A B : Finset (Vertex R k N C s)) (hdis : Disjoint A B)
    (hA : ((graph hloop).induce (A : Set (Vertex R k N C s))).CliqueFree s)
    (hcard : A.card + B.card ≤ k) :
    ∃ v : Vertex R k N C s, v ∉ A ∧ v ∉ B ∧
      (∀ a ∈ A, (graph hloop).Adj v a) ∧ (∀ b ∈ B, ¬ (graph hloop).Adj v b) := by
  classical
  obtain ⟨P, hP, hexclude, hpreserve⟩ := choose_queries A B hdis hcard hN
  let types (a : Vertex R k N C s) := τ a.val
  obtain ⟨w, hw⟩ := hpred (A.toList.map types) (by simpa using (show A.card ≤ k by omega))
  obtain ⟨w', hw'⟩ := hdefault w
  let inputColors : Finset (Symbol W k N C) := (A ∪ B).image (fun a => Symbol.color (color a.val))
  let targets (b : Vertex R k N C s) :=
    (Finset.univ : Finset (Fin k)).image (fun i => b.val.val (.value i 1))
  let forbidden := inputColors ∪ B.biUnion targets
  let colors := (Finset.univ : Finset (Fin C)).image (Symbol.color : Fin C → Symbol W k N C)
  have hc : colors.card = C := by
    dsimp only [colors]
    rw [Finset.card_image_of_injective _ (fun _ _ he => Symbol.color.inj he)]
    simp
  have hin : inputColors.card ≤ k :=
    Finset.card_image_le.trans ((Finset.card_union_le _ _).trans hcard)
  have ht (b : Vertex R k N C s) : (targets b).card ≤ k := by
    simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))
      (f := fun i => b.val.val (.value i 1)))
  have hforb : forbidden.card ≤ k + k * k :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hin
      ((Finset.card_biUnion_le_card_mul _ _ _ (fun b _ => ht b)).trans
        (Nat.mul_le_mul_right k (by omega))))
  obtain ⟨code, hcode, havoid⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (hforb.trans_lt (hc ▸ hC))
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hcode
  obtain ⟨u, hcolor, hArc⟩ := label_for_extension P (show A.card ≤ k by omega) hP w w' c hw'
    (fun a ha => hw _ (List.mem_map.mpr ⟨a, by simpa using ha, rfl⟩))
  have hnoIn (b : Vertex R k N C s) (hb : b ∈ B) : ¬ Arc b.val u := by
    rintro ⟨i, hi⟩
    apply havoid
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hb, ?_⟩)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (passes_color hi).trans
      (congrArg Symbol.color hcolor)⟩
  have hnoOut (b : Vertex R k N C s) (hb : b ∈ B) : ¬ Arc u b.val := by
    intro h
    obtain ⟨a, ha, _, _, hmatch⟩ := (hArc _).mp h
    exact hexclude a ha b hb hmatch
  have hretain : ¬ ∃ v : Fin s → RawVertex R k N C,
      (∀ j, Arc u (v j)) ∧ IsTransitiveTournament Arc v := by
    rintro ⟨v, hv, hTT⟩
    have hasi (j : Fin s) := (hArc (v j)).mp (hv j)
    let a (j : Fin s) := (hasi j).choose
    have ha (j : Fin s) := (hasi j).choose_spec
    have hne {i j : Fin s} (hij : i < j) : a i ≠ a j := by
      intro he
      have ht : τ (v i) = τ (v j) := (ha i).2.1.trans
        ((congrArg (fun b : Vertex R k N C s => τ b.val) he).trans (ha j).2.1.symm)
      exact hloop _ (ht ▸ arc_type (hTT i j hij))
    have hpres (i j : Fin s) (hij : i < j) : Arc (a i).val (a j).val := by
      by_contra hmissing
      exact hpreserve (a i) (ha i).1 (a j) (ha j).1 (hne hij) hmissing
        (v i) (v j) (ha i).2.2.2 (ha j).2.2.2 (hTT i j hij)
    let f (i : Fin s) : ↥(A : Set (Vertex R k N C s)) := ⟨a i, (ha i).1⟩
    have hf : Function.Injective f := by
      intro i j he
      have he' : a i = a j := congrArg Subtype.val he
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact (hne hij he').elim
      · rfl
      · exact (hne hji he'.symm).elim
    apply hA (Finset.univ.image f)
    refine ⟨?_, by rw [Finset.card_image_of_injective _ hf]; simp⟩
    intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact Or.inl (hpres i j hij)
    · exact (hxy rfl).elim
    · exact Or.inr (hpres j i hji)
  let v : Vertex R k N C s := ⟨u, hretain⟩
  have hout : v ∉ A ∪ B := by
    intro hv
    apply havoid
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨v, hv, congrArg Symbol.color hcolor⟩)
  refine ⟨v, fun h => hout (Finset.mem_union_left _ h), fun h => hout (Finset.mem_union_right _ h),
    ?_, ?_⟩
  · intro a ha
    exact Or.inl ((hArc _).mpr ⟨a, ha, rfl, rfl, fun _ _ => rfl⟩)
  · intro b hb h
    exact h.elim (hnoOut b hb) (hnoIn b hb)

end RawVertex

namespace Haight

/-- The value of a digit at place value `weight`, in radix `radix`. -/
private def digit (weight radix x : ℕ) : ℕ := x / weight % radix

private theorem digit_congr {w b q x y : ℕ} (hdiv : w * b ∣ q) (h : x ≡ y [MOD q]) :
    digit w b x = digit w b y := by
  have he : x % (w * b) = y % (w * b) := h.of_dvd hdiv
  simpa only [digit, Nat.mod_mul_right_div_self] using congrArg (· / w) he

private theorem sum_split (l : List ℕ) (w : ℕ) :
    (l.map (· % w)).sum + w * (l.map (· / w)).sum = l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    calc
      x % w + (l.map (· % w)).sum + (w * (x / w) + w * (l.map (· / w)).sum) =
          (x % w + w * (x / w)) + ((l.map (· % w)).sum + w * (l.map (· / w)).sum) := by
        abel
      _ = x + l.sum := by rw [Nat.mod_add_div, ih]

private theorem sum_mod_lt (l : List ℕ) (h : l ≠ []) {w : ℕ} (hw : 0 < w) :
    (l.map (· % w)).sum < l.length * w := by
  have hle (l : List ℕ) : (l.map (· % w)).sum ≤ l.length * w := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      exact (Nat.add_le_add (Nat.mod_lt x hw).le ih).trans_eq (Nat.add_comm _ _)
  cases l with
  | nil => exact (h rfl).elim
  | cons x l =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    exact (Nat.add_lt_add_of_lt_of_le (Nat.mod_lt x hw) (hle l)).trans_eq (Nat.add_comm _ _)

/-- The sum of the lower places gives a carry strictly less than the number of summands. -/
private theorem digit_sum (l : List ℕ) (h : l ≠ []) {w : ℕ} (hw : 0 < w) (b : ℕ) :
    ∃ c, c < l.length ∧ digit w b l.sum = ((l.map (digit w b)).sum + c) % b := by
  let c := (l.map (· % w)).sum / w
  refine ⟨c, Nat.div_lt_of_lt_mul ?_, ?_⟩
  · simpa only [Nat.mul_comm w l.length] using sum_mod_lt l h hw
  · have hsum : l.sum / w = (l.map (· / w)).sum + c := by
      rw [← sum_split l w, Nat.add_mul_div_left _ _ hw, Nat.add_comm]
    have hmod (s : List ℕ) :
        (s.map (· / w)).sum ≡ (s.map (digit w b)).sum [MOD b] := by
      induction s with
      | nil => rfl
      | cons x s ih => exact (Nat.mod_modEq (x / w) b).symm.add ih
    change l.sum / w % b = _
    rw [hsum]
    exact (hmod l).add_right c

/-- The generalized decimal encoding of a list of digits in one radix. -/
private theorem ofDigits_digit {b : ℕ} (hb : 0 < b) {l : List ℕ}
    (hl : ∀ d ∈ l, d < b) (i : ℕ) :
    digit (b ^ i) b (Nat.ofDigits b l) = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [digit]
  | cons d l ih =>
    have hd : d < b := hl d (by simp)
    cases i with
    | zero => simp [digit, Nat.ofDigits, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    | succ i =>
      have hdiv : Nat.ofDigits b (d :: l) / b = Nat.ofDigits b l := by
        change (d + b * Nat.ofDigits b l) / b = Nat.ofDigits b l
        rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hd, zero_add]
      simpa only [digit, pow_succ', ← Nat.div_div_eq_div_mul, hdiv, List.getD_cons_succ] using
        ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) i

end Haight


namespace Haight

/-- Write the lowest place in radix `L`, the middle places in radix `p`,
and the highest place in radix `q`. -/
private def block (L p n h : ℕ) (middle : List ℕ) (bottom : ℕ) : ℕ :=
  L * (Nat.ofDigits p middle + p ^ n * h) + bottom

private theorem block_lt {L p n q h bottom : ℕ} {middle : List ℕ}
    (hp : 1 < p) (hm : middle.length = n) (hd : ∀ d ∈ middle, d < p)
    (hh : h < q) (hb : bottom < L) :
    block L p n h middle bottom < (L * p ^ n) * q := by
  have hmid : Nat.ofDigits p middle < p ^ n := by
    rw [← hm]
    exact Nat.ofDigits_lt_base_pow_length hp hd
  have htop : Nat.ofDigits p middle + p ^ n * h < p ^ n * q := by
    have hmul := Nat.mul_le_mul_left (p ^ n) (show h + 1 ≤ q by omega)
    rw [Nat.mul_succ] at hmul
    omega
  have hmul := Nat.mul_le_mul_left L
    (show Nat.ofDigits p middle + p ^ n * h + 1 ≤ p ^ n * q by omega)
  rw [Nat.mul_succ] at hmul
  unfold block
  rw [Nat.mul_assoc]
  omega

private theorem block_high {L p n q h bottom : ℕ} {middle : List ℕ}
    (hp : 1 < p) (hm : middle.length = n) (hd : ∀ d ∈ middle, d < p)
    (hh : h < q) (hb : bottom < L) :
    digit (L * p ^ n) q (block L p n h middle bottom) = h := by
  have hmid : Nat.ofDigits p middle < p ^ n := by
    rw [← hm]
    exact Nat.ofDigits_lt_base_pow_length hp hd
  have hlow : L * Nat.ofDigits p middle + bottom < L * p ^ n := by
    have hn := Nat.mul_le_mul_left L (show Nat.ofDigits p middle + 1 ≤ p ^ n by omega)
    rw [Nat.mul_succ] at hn
    omega
  have he : block L p n h middle bottom =
      (L * Nat.ofDigits p middle + bottom) + (L * p ^ n) * h := by
    unfold block
    ring
  have hweight : 0 < L * p ^ n := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  rw [he, digit, Nat.add_mul_div_left _ _ hweight, Nat.div_eq_of_lt hlow, zero_add,
    Nat.mod_eq_of_lt hh]

private theorem block_middle {L p n h bottom : ℕ} {middle : List ℕ}
    (hp : 1 < p) (_hm : middle.length = n) (hd : ∀ d ∈ middle, d < p)
    (hb : bottom < L) {i : ℕ} (hi : i < n) :
    digit (L * p ^ i) p (block L p n h middle bottom) = middle.getD i 0 := by
  rw [digit, ← Nat.div_div_eq_div_mul, block, Nat.add_comm,
    Nat.add_mul_div_left _ _ (by omega : 0 < L), Nat.div_eq_of_lt hb, zero_add]
  have hdiv : p ^ i * p ∣ p ^ n := by
    rw [← pow_succ]
    exact pow_dvd_pow _ (by omega)
  have hcong : Nat.ofDigits p middle + p ^ n * h ≡ Nat.ofDigits p middle [MOD p ^ n] := by
    simp [Nat.ModEq, Nat.add_mul_mod_self_left]
  exact (digit_congr hdiv hcong).trans (ofDigits_digit (by omega) hd i)

private def encodedTerms (k : ℕ) (a b : Fin k → ℕ) (ε : Fin k → Bool) : List ℕ :=
  (List.ofFn fun i => if ε i then [a i, b i] else [a i]).flatten

private theorem encodedTerms_sum {M : Type*} [AddCommMonoid M] {k : ℕ}
    (a b : Fin k → ℕ) (ε : Fin k → Bool) (g : ℕ → M) :
    ((encodedTerms k a b ε).map g).sum =
      ∑ i, (g (a i) + if ε i then g (b i) else 0) := by
  rw [encodedTerms, List.map_flatten, List.sum_flatten, List.map_ofFn, List.map_ofFn,
    List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  cases h : ε i <;> simp [h]

private theorem encodedTerms_length {k : ℕ} (a b : Fin k → ℕ) (ε : Fin k → Bool) :
    k ≤ (encodedTerms k a b ε).length ∧ (encodedTerms k a b ε).length ≤ 2 * k := by
  have hsum := encodedTerms_sum a b ε (fun _ => (1 : ℕ))
  have hones (l : List ℕ) : (l.map fun _ => (1 : ℕ)).sum = l.length := by
    induction l with
    | nil => rfl
    | cons _ l ih => simp [Nat.add_comm]
  rw [hones] at hsum
  rw [hsum]
  constructor
  · simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
      (fun i _ => (Nat.le_add_right 1 (if ε i then 1 else 0))))
  · simpa [Nat.mul_comm] using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
      (fun i _ => show 1 + (if ε i then 1 else 0) ≤ 2 by cases ε i <;> decide))

end Haight


namespace Haight

private def term {q : ℕ} (f : ZMod q → ZMod q) (v : ZMod q) (ε : Bool) : ZMod q :=
  if ε then f v + v else f v

private def Omits {q : ℕ} (k j length : ℕ) (f : ZMod q → ZMod q) (a : ZMod q) : Prop :=
  ∀ (v : Fin k → ZMod q) (ε : Fin k → Bool), (Finset.univ.image v).card ≤ j →
    ∀ r : ℕ, r < length → (∑ i, term f (v i) (ε i)) ≠ a + (r : ZMod q)

private theorem cast_modulus {q n : ℕ} : ((n % q : ℕ) : ZMod q) = (n : ZMod q) :=
  (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod _ _)

/-- The two classes in Haight's mixed-radix induction. A sum from the first class
is excluded at the highest place. For the second class, a middle place is assigned
to its reduced choice, and the prescribed modular equation leaves only the carry
at that place. -/
private theorem lift_omission {q k j length : ℕ} (hq : 0 < q) (hk : 0 < k)
    (hL : 0 < length) {f : ZMod q → ZMod q} {start : ZMod q}
    (old : Omits k j (2 * k) f start) :
    ∃ Q, 0 < Q ∧ ∃ (g : ZMod Q → ZMod Q) (a : ZMod Q), Omits k (j + 1) length g a := by
  classical
  let _ : NeZero q := ⟨hq.ne'⟩
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (2 * k + 2)
  let _ : Fact p.Prime := ⟨hprime⟩
  have hp₁ : 1 < p := by omega
  let Counts := (ZMod q → Fin (k + 1)) × (ZMod q → Fin (k + 1))
  let n := Fintype.card Counts
  let e := Fintype.equivFin Counts
  let w := length * p ^ n
  let Q := w * q
  have hw : 0 < w := Nat.mul_pos hL (pow_pos (by omega) _)
  have hQ : 0 < Q := Nat.mul_pos hw hq
  let _ : NeZero Q := ⟨hQ.ne'⟩
  let high (v : ZMod Q) : ZMod q := (digit w q v.val : ZMod q)
  let aux (v : ZMod Q) (c : Counts) : ZMod p :=
    -(((c.2 (high v) : ℕ) : ZMod p) / ((c.1 (high v) : ℕ) : ZMod p)) *
      (digit (length * p ^ (e c).val) p v.val : ZMod p)
  let pack (v : ZMod Q) := List.ofFn fun i : Fin n => (aux v (e.symm i)).val
  have hpack (v : ZMod Q) : (pack v).length = n := by simp [pack]
  have hdigits (v : ZMod Q) (d : ℕ) (hd : d ∈ pack v) : d < p := by
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hd
    rw [← hi]
    exact ZMod.val_lt _
  let g (v : ZMod Q) : ZMod Q := (block length p n (f (high v)).val (pack v) 0 : ℕ)
  have hg (v : ZMod Q) : (g v).val = block length p n (f (high v)).val (pack v) 0 :=
    ZMod.val_natCast_of_lt (block_lt hp₁ (hpack _) (hdigits _) (ZMod.val_lt _) hL)
  have hhigh (v : ZMod Q) : (digit w q (g v).val : ZMod q) = f (high v) := by
    rw [hg, block_high hp₁ (hpack _) (hdigits _) (ZMod.val_lt _) hL, ZMod.natCast_zmod_val]
  have hmid (v : ZMod Q) (c : Counts) :
      (digit (length * p ^ (e c).val) p (g v).val : ZMod p) = aux v c := by
    rw [hg, block_middle hp₁ (hpack _) (hdigits _) hL (e c).isLt]
    have hi : (e c).val < n := (e c).isLt
    simp [pack, List.getD_eq_getElem?_getD, hi]
  let targetHigh := start + (2 * k - 1 : ℕ)
  let targetMiddle := List.replicate n (p - 1)
  let target (r : ℕ) := block length p n targetHigh.val targetMiddle r
  have htlen : targetMiddle.length = n := by simp [targetMiddle]
  have htdigits {d : ℕ} (hd : d ∈ targetMiddle) : d < p := by
    have he := List.eq_of_mem_replicate hd
    omega
  have htarget (r : ℕ) (hr : r < length) : target r < Q :=
    block_lt hp₁ htlen (fun _ => htdigits) (ZMod.val_lt _) hr
  let start' : ZMod Q := (target 0 : ℕ)
  refine ⟨Q, hQ, g, start', fun v ε hv r hr he => ?_⟩
  let l := encodedTerms k (fun i => (g (v i)).val) (fun i => (v i).val) ε
  have hlen := encodedTerms_length (fun i => (g (v i)).val) (fun i => (v i).val) ε
  have hl : l ≠ [] := by
    intro he
    have hlen₀ := hlen.1
    change k ≤ l.length at hlen₀
    simp [he] at hlen₀
    omega
  have lcast (b : ℕ) (D : ℕ → ℕ) :
      (((l.map D).sum : ℕ) : ZMod b) =
        ∑ i, (((D (g (v i)).val : ℕ) : ZMod b) +
          if ε i then ((D (v i).val : ℕ) : ZMod b) else 0) := by
    rw [Nat.cast_list_sum]
    simp only [List.map_map]
    exact encodedTerms_sum _ _ _ (fun x => (D x : ZMod b))
  have hcast : (l.sum : ZMod Q) = ∑ i, term g (v i) (ε i) := by
    simpa only [List.map_id, id_eq, ZMod.natCast_zmod_val, term, apply_ite, add_zero]
      using lcast Q id
  have hstart : start' + (r : ZMod Q) = (target r : ZMod Q) := by
    change (target 0 : ZMod Q) + (r : ZMod Q) = _
    rw [← Nat.cast_add]
    simp [target, block]
  have hcong : l.sum ≡ target r [MOD Q] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (hcast.trans (he.trans hstart))
  let u (i : Fin k) := high (v i)
  by_cases hcard : (Finset.univ.image u).card ≤ j
  · obtain ⟨c, hc, hs⟩ := digit_sum l hl hw q
    have hc' : c < 2 * k := hc.trans_le hlen.2
    have htargetHigh : digit w q (target r) = targetHigh.val :=
      block_high hp₁ htlen (fun _ => htdigits) (ZMod.val_lt _) hr
    have hdigit := (digit_congr (dvd_refl Q) hcong).symm.trans hs
    rw [htargetHigh] at hdigit
    have hfield := congrArg (fun x : ℕ => (x : ZMod q)) hdigit
    rw [ZMod.natCast_zmod_val, cast_modulus, Nat.cast_add, lcast] at hfield
    dsimp only [targetHigh] at hfield
    have hproj : (∑ i, ((digit w q (g (v i)).val : ZMod q) +
          if ε i then (digit w q (v i).val : ZMod q) else 0)) =
        ∑ i, term f (u i) (ε i) := by
      apply Finset.sum_congr rfl
      intro i _
      cases ε i <;> simp [hhigh, term, u, high]
    rw [hproj] at hfield
    apply old u ε hcard (2 * k - 1 - c) (by omega)
    apply add_right_cancel (b := (c : ZMod q))
    rw [← hfield, add_assoc, ← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  · have himage : (Finset.univ.image u).card ≤ (Finset.univ.image v).card := by
      change (Finset.univ.image (high ∘ v)).card ≤ _
      rw [← Finset.image_image]
      exact Finset.card_image_le
    have hinj : Set.InjOn high (Finset.univ.image v) := by
      apply Finset.card_image_iff.mp
      rw [Finset.image_image]
      change (Finset.univ.image u).card = (Finset.univ.image v).card
      omega
    let fiber (b : ZMod q) := Finset.univ.filter (fun i : Fin k => u i = b)
    let yes (b : ZMod q) := (fiber b).filter (fun i => ε i = true)
    have hfiber (b : ZMod q) : (fiber b).card ≤ k := by
      simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin k))) (fun i => u i = b)
    have hyes (b : ZMod q) : (yes b).card ≤ (fiber b).card := Finset.card_filter_le ..
    let m : Counts :=
      (fun b => ⟨(fiber b).card, Nat.lt_succ_of_le (hfiber b)⟩,
       fun b => ⟨(yes b).card, Nat.lt_succ_of_le ((hyes b).trans (hfiber b))⟩)
    let i := e m
    let weight := length * p ^ i.val
    have hweight : 0 < weight := Nat.mul_pos hL (pow_pos (by omega) _)
    let X (b : ZMod q) : ZMod p :=
      if hb : ∃ h : Fin k, u h = b then (digit weight p (v hb.choose).val : ZMod p) else 0
    have hx (h : Fin k) : (digit weight p (v h).val : ZMod p) = X (u h) := by
      have hex : ∃ z : Fin k, u z = u h := ⟨h, rfl⟩
      rw [show X (u h) = (digit weight p (v hex.choose).val : ZMod p) by
        simp only [X, dite_eq_left hex]]
      have heq := hinj (Finset.mem_image_of_mem v (Finset.mem_univ h))
        (Finset.mem_image_of_mem v (Finset.mem_univ hex.choose)) hex.choose_spec.symm
      rw [heq]
    let summand (h : Fin k) : ZMod p :=
      -((yes (u h)).card / ((fiber (u h)).card : ZMod p)) * X (u h) +
        if ε h = true then X (u h) else 0
    have hrep (h : Fin k) :
        (digit weight p (g (v h)).val : ZMod p) +
            (if ε h then (digit weight p (v h).val : ZMod p) else 0) = summand h := by
      rw [show (digit weight p (g (v h)).val : ZMod p) = aux (v h) m from hmid _ _]
      change -(↑(yes (u h)).card / (↑(fiber (u h)).card : ZMod p)) *
        ↑(digit weight p (v h).val) + (if ε h then ↑(digit weight p (v h).val) else 0) = _
      rw [hx]
    have hfibers (b : ZMod q) : ∑ h ∈ fiber b, summand h = 0 := by
      have heq (h : Fin k) (hh : h ∈ fiber b) : u h = b := (Finset.mem_filter.mp hh).2
      have hs : (∑ h ∈ fiber b, summand h) = ∑ h ∈ fiber b,
          (-( (yes b).card / ((fiber b).card : ZMod p)) * X b +
            if ε h = true then X b else 0) :=
        Finset.sum_congr rfl (fun h hh => by simp only [summand, heq h hh])
      rw [hs, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul]
      by_cases hzero : (fiber b).card = 0
      · have hEmpty := Finset.card_eq_zero.mp hzero
        simp [yes, hEmpty]
      · have hnz : ((fiber b).card : ZMod p) ≠ 0 := by
          rw [ne_eq, ZMod.natCast_eq_zero_iff]
          intro hd
          have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hzero) hd
          have := hfiber b
          omega
        change (↑(fiber b).card : ZMod p) * (-(↑(yes b).card / ↑(fiber b).card) * X b) +
          ↑(yes b).card * X b = 0
        field_simp [hnz]
        ring
    have htotal : ((l.map (digit weight p)).sum : ZMod p) = 0 := by
      rw [lcast, Finset.sum_congr rfl (fun h _ => hrep h)]
      rw [← Finset.sum_fiberwise_of_maps_to (g := u)
        (t := (Finset.univ : Finset (ZMod q))) (fun _ _ => Finset.mem_univ _) summand]
      exact Finset.sum_eq_zero fun b _ => hfibers b
    obtain ⟨c, hc, hs⟩ := digit_sum l hl hweight p
    have hc' : c < 2 * k := hc.trans_le hlen.2
    have hwdiv : weight * p ∣ Q := by
      have hpdiv : p ^ (i.val + 1) ∣ p ^ n := pow_dvd_pow _ (by have := i.isLt; omega)
      have hdiv := Nat.mul_dvd_mul_left length hpdiv
      exact (by simpa [weight, w, pow_succ, Nat.mul_assoc] using hdiv : weight * p ∣ w).trans
        (dvd_mul_right _ _)
    have hdt : digit weight p (target r) = p - 1 := by
      have hm := block_middle (h := targetHigh.val) hp₁ htlen (fun _ => htdigits) hr i.isLt
      have hi : i.val < n := i.isLt
      simpa only [target, targetMiddle, List.getD_eq_getElem?_getD,
        List.getElem?_replicate_of_lt hi, Option.getD_some] using hm
    have hd := (digit_congr hwdiv hcong).symm.trans hs
    rw [hdt] at hd
    have ha := congrArg (fun x : ℕ => (x : ZMod p)) hd
    rw [cast_modulus, Nat.cast_add, htotal, zero_add] at ha
    have heq := congrArg ZMod.val ha
    rw [ZMod.val_natCast_of_lt (show p - 1 < p by omega),
      ZMod.val_natCast_of_lt (show c < p by omega)] at heq
    omega

end Haight

namespace Haight

private theorem mixed_radix (k : ℕ) (hk : 0 < k) (j : ℕ) :
    ∀ length, 0 < length →
      ∃ q, 0 < q ∧ ∃ (f : ZMod q → ZMod q) (a : ZMod q), Omits k j length f a := by
  induction j with
  | zero =>
    intro length hlength
    refine ⟨1, Nat.one_pos, fun _ => 0, 0, fun v ε hv => ?_⟩
    have hm : v ⟨0, hk⟩ ∈ Finset.univ.image v :=
      Finset.mem_image_of_mem v (Finset.mem_univ _)
    exact (Nat.not_lt_zero _ ((Finset.card_pos.mpr ⟨_, hm⟩).trans_le hv)).elim
  | succ j ih =>
    intro length hlength
    obtain ⟨q, hq, f, a, hold⟩ := ih (2 * k) (by omega)
    exact lift_omission hq hk hlength hold

end Haight

/-- Theorem 2.3. Haight's mixed-radix construction of difference covers of a cyclic group. -/
private theorem haight (k length : ℕ) (hk : 0 < k) (hlength : 0 < length) :
    ∃ q, 0 < q ∧ ∃ (D : Set (ZMod q)) (a : ZMod q),
      IsDifferenceCover D ∧ ∀ j : ℕ, j < length → ¬ InSumset D k (a + (j : ZMod q)) := by
  classical
  obtain ⟨q, hq, f, a, h⟩ := Haight.mixed_radix k hk k length hlength
  let D : Set (ZMod q) := {d | ∃ w ε, Haight.term f w ε = d}
  refine ⟨q, hq, D, a, ?_, ?_⟩
  · intro w
    exact ⟨f w + w, ⟨w, true, rfl⟩, f w, ⟨w, false, rfl⟩, by abel⟩
  · rintro r hr ⟨l, hl, hD, hs⟩
    let v (i : Fin k) := l[(Fin.cast hl.symm i).val]
    have hex (i : Fin k) : ∃ w ε, Haight.term f w ε = v i :=
      hD _ (List.getElem_mem (Fin.cast hl.symm i).isLt)
    let w (i : Fin k) := (hex i).choose
    let ε (i : Fin k) := (hex i).choose_spec.choose
    have hterm (i : Fin k) : Haight.term f (w i) (ε i) = v i :=
      (hex i).choose_spec.choose_spec
    have hlist : List.ofFn v = l := by
      dsimp only [v]
      subst k
      exact List.ofFn_getElem
    apply h w ε (Finset.card_image_le.trans (by simp)) r hr
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← List.sum_ofFn, hlist]
    exact hs

private theorem sum_map_add {W : Type*} [AddCommMonoid W] (l : List W) (a : W) :
    (l.map (· + a)).sum = l.sum + l.length • a := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, succ_nsmul]
    abel

/-- Lemma 2.2. Anbalagan et al., Corollary 4.2. -/
private theorem cyclic_difference_cover (k : ℕ) (hk : 0 < k) :
    ∃ q, 0 < q ∧ ∃ D : Set (ZMod q), IsDifferenceCover D ∧ ¬ InSumset D k 0 := by
  obtain ⟨q, hq, X, a, hdiff, hmiss⟩ := haight k k hk hk
  let _ : NeZero q := ⟨hq.ne'⟩
  have hmultiple : ∃ j : ℕ, j < k ∧ ∃ y : ZMod q, a + (j : ZMod q) = k • y := by
    let u := a.val
    have hu : (u : ZMod q) = a := ZMod.natCast_zmod_val a
    have hdiv := Nat.mod_add_div u k
    by_cases hzero : u % k = 0
    · refine ⟨0, hk, ((u / k : ℕ) : ZMod q), ?_⟩
      have he : u = k * (u / k) := by omega
      simpa only [hu, Nat.cast_zero, add_zero, Nat.cast_mul, nsmul_eq_mul] using
        congrArg (fun u : ℕ => (u : ZMod q)) he
    · let j := k - u % k
      have hmod := Nat.mod_lt u hk
      have he : u + j = k * (u / k + 1) := by
        dsimp [j]
        rw [Nat.mul_succ]
        omega
      refine ⟨j, by dsimp [j]; omega, ((u / k + 1 : ℕ) : ZMod q), ?_⟩
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, hu, nsmul_eq_mul] using
        congrArg (fun u : ℕ => (u : ZMod q)) he
  obtain ⟨j, hj, y, hy⟩ := hmultiple
  let Y : Set (ZMod q) := {w | w + y ∈ X}
  refine ⟨q, hq, Y, ?_, ?_⟩
  · intro w
    obtain ⟨d, hd, e, he, hde⟩ := hdiff w
    refine ⟨d - y, ?_, e - y, ?_, ?_⟩
    · simpa [Y] using hd
    · simpa [Y] using he
    · rw [← hde]
      abel
  · rintro ⟨l, hl, hY, hsum⟩
    apply hmiss j hj
    refine ⟨l.map (· + y), by simp [hl], ?_, ?_⟩
    · intro x hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      exact hY d hd
    · rw [sum_map_add, hl, hsum, zero_add, hy]

private structure DifferenceCover (m : ℕ) where
  Carrier : Type
  [finiteCarrier : Fintype Carrier]
  [groupCarrier : AddCommGroup Carrier]
  D : Set Carrier
  difference : IsDifferenceCover D
  omit_zero : ¬ InSum D m 0

attribute [local instance] DifferenceCover.finiteCarrier DifferenceCover.groupCarrier

/-- Lemma 2.1. Take the product of the covers for each number of summands. -/
private theorem difference_cover (m : ℕ) : Nonempty (DifferenceCover m) := by
  classical
  have each (i : Fin m) := cyclic_difference_cover (i.val + 1) (Nat.succ_pos _)
  let q (i : Fin m) := (each i).choose
  have hq (i : Fin m) : 0 < q i := (each i).choose_spec.1
  let _ : ∀ i : Fin m, NeZero (q i) := fun i => ⟨(hq i).ne'⟩
  let D (i : Fin m) := (each i).choose_spec.2.choose
  have hD (i : Fin m) := (each i).choose_spec.2.choose_spec
  let X : Set (∀ i : Fin m, ZMod (q i)) := {d | ∀ i, d i ∈ D i}
  refine ⟨{ Carrier := ∀ i : Fin m, ZMod (q i)
            D := X
            difference := ?_
            omit_zero := ?_ }⟩
  · intro w
    have hex (i : Fin m) := (hD i).1 (w i)
    let u (i : Fin m) := (hex i).choose
    let v (i : Fin m) := (hex i).choose_spec.2.choose
    exact ⟨u, fun i => (hex i).choose_spec.1, v, fun i => (hex i).choose_spec.2.choose_spec.1,
      funext fun i => (hex i).choose_spec.2.choose_spec.2⟩
  · rintro ⟨j, hj, hjm, l, hl, hX, hsum⟩
    let i : Fin m := ⟨j - 1, by omega⟩
    apply (hD i).2
    refine ⟨l.map (fun d => d i), by simp [hl, i]; omega, ?_, ?_⟩
    · intro d hd
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      exact hX e he i
    · let ev := Pi.evalAddMonoidHom (fun i => ZMod (q i)) i
      change (l.map ev).sum = 0
      rw [← map_list_sum, hsum, map_zero]

private theorem InSum.mono {W : Type*} [AddMonoid W] {D : Set W}
    {m n : ℕ} {w : W} (h : InSum D m w) (hmn : m ≤ n) : InSum D n w := by
  obtain ⟨j, hj, hjm, hsum⟩ := h
  exact ⟨j, hj, hjm.trans hmn, hsum⟩

private inductive Walk {W : Type*} (R : W → W → Prop) : W → W → ℕ → Prop
  | edge {a b} : R a b → Walk R a b 1
  | snoc {a b c n} : Walk R a b n → R b c → Walk R a c (n + 1)

/-- Proposition 2.4. A closed directed walk of length at most `t` would give a forbidden sum. -/
private theorem no_short_closed_walk {W : Type*} [AddCommGroup W] {D : Set W}
    {t h : ℕ} (hzero : ¬ InSum D (t * h) 0) {w : W} {n : ℕ} (hn : n ≤ t) :
    ¬ Walk (fun a b => InSum D h (a - b)) w w n := by
  have walks {a b : W} {n : ℕ} (hwalk : Walk (fun a b => InSum D h (a - b)) a b n) :
      InSum D (n * h) (a - b) := by
    induction hwalk with
    | edge he => simpa using he
    | @snoc b c n _ he ih =>
      rw [Nat.succ_mul]
      simpa only [show a - b + (b - c) = a - c by abel] using ih.add he
  intro hwalk
  exact hzero (by simpa using (walks hwalk).mono (Nat.mul_le_mul_right h hn))

private theorem eccf_comap_equiv {U V : Type*} {G : SimpleGraph V} {k t : ℕ}
    (hG : IsKTECCF G k t) (e : U ≃ V) : IsKTECCF (G.comap e) k t := by
  classical
  let iso := SimpleGraph.Iso.comap e G
  refine ⟨hG.1.comap iso.isContained, ?_⟩
  intro A B hdis hA hcard
  have hm {S : Finset U} {x : U} (hx : x ∈ S) : e x ∈ S.map e.toEmbedding :=
    Finset.mem_map.mpr ⟨x, hx, rfl⟩
  have hdis' : Disjoint (A.map e.toEmbedding) (B.map e.toEmbedding) := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hvA
    obtain ⟨b, hb, he⟩ := Finset.mem_map.mp hvB
    exact Finset.disjoint_left.mp hdis ((e.injective he).symm ▸ ha) hb
  have hbij : Set.BijOn iso (A : Set U) (A.map e.toEmbedding : Set V) := by
    refine ⟨fun _ hx => hm hx, e.injective.injOn, ?_⟩
    intro y hy
    exact Finset.mem_map.mp hy
  have hA' : (G.induce (A.map e.toEmbedding : Set V)).CliqueFree (t - 1) :=
    hA.comap (iso.induce hbij).symm.isContained
  obtain ⟨v, hvA, hvB, hcomplete, hanticomplete⟩ :=
    hG.2 _ _ hdis' hA' (by simpa using hcard)
  refine ⟨e.symm v, fun ha => hvA ?_, fun hb => hvB ?_, ?_, ?_⟩
  · simpa using hm ha
  · simpa using hm hb
  · intro a ha
    simpa using hcomplete (e a) (hm ha)
  · intro b hb
    simpa using hanticomplete (e b) (hm hb)

/-- Corollary 2.8, for `k ≥ 2` and `t ≥ 3`. -/
private theorem exists_eccf_construction (k t : ℕ) (hk : 2 ≤ k) (ht : 3 ≤ t) :
    ∃ n, ∃ G : SimpleGraph (Fin n), IsKTECCF G k t := by
  classical
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  let h := Nat.clog 2 k
  have hh : 0 < h := Nat.clog_pos (by decide) hk
  obtain ⟨W⟩ := difference_cover (s.succ * h)
  let R (a b : W.Carrier) := InSum W.D h (a - b)
  have hloop (a : W.Carrier) : ¬ R a a :=
    fun ha => no_short_closed_walk W.omit_zero (by omega : 1 ≤ s.succ) (Walk.edge ha)
  have hopp (a b : W.Carrier) (hab : R a b) (hba : R b a) : False :=
    no_short_closed_walk W.omit_zero (by omega : 2 ≤ s.succ) ((Walk.edge hab).snoc hba)
  have htri (a b c : W.Carrier) (hab : R a b) (hbc : R b c) (hca : R c a) : False :=
    no_short_closed_walk W.omit_zero ht (((Walk.edge hab).snoc hbc).snoc hca)
  have hdefault (a : W.Carrier) : ∃ b, R a b := by
    obtain ⟨d, hd, _, _, _⟩ := W.difference 0
    exact ⟨a - d, 1, Nat.one_pos, hh, by simpa using inSumset_one hd⟩
  let N := k - 1 + 3 * k * (k - 1)
  let C := k + k * k + 1
  let V := RawVertex.Vertex R k N C s
  let _ : Fintype V := Fintype.ofFinite V
  let G : SimpleGraph V := RawVertex.graph hloop
  have hG : IsKTECCF G k s.succ := by
    refine ⟨RawVertex.graph_cliqueFree hloop hopp htri, ?_⟩
    exact RawVertex.graph_extension hloop (common_predecessor W.difference hk) hdefault
      le_rfl (Nat.lt_succ_self _)
  let e := (Fintype.equivFin V).symm
  exact ⟨Fintype.card V, G.comap e, eccf_comap_equiv hG e⟩

/-- Theorem 1.2. For all positive integers `k` and `t`,
there exists a finite `(k, t)`-ECCF graph. -/
public theorem exists_finite_k_t_eccf (k t : ℕ) (hk : 0 < k) (ht : 0 < t) :
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), IsKTECCF G k t := by
  by_cases ht₁ : t = 1
  · subst t
    exact exists_eccf_one k
  by_cases ht₂ : t = 2
  · subst t
    exact exists_eccf_two k
  by_cases hk₁ : k = 1
  · subst k
    exact exists_eccf_path (by omega)
  exact exists_eccf_construction k t (by omega) (by omega)

/-- Theorem 1.1. For all positive integers `k`, there exists a finite `k`-ECTF graph. -/
public theorem exists_finite_k_ectf (k : ℕ) (hk : 0 < k) :
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), IsKECTF G k := by
  obtain ⟨n, G, hG, hext⟩ := exists_finite_k_t_eccf k 3 hk (by decide)
  refine ⟨n, G, hG, fun A B hdis hA hcard => hext A B hdis ?_ hcard⟩
  apply cliqueFree_two.mpr
  ext u v
  simp only [bot_adj, iff_false]
  intro huv
  exact hA u.property v.property (G.ne_of_adj huv) huv

end ECCF.Proofs

module

public import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Statements of Theorems 1.1 and 1.2 on finite existentially complete clique-free graphs. -/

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

/-- Theorem 1.1. For all positive integers `k`, there exists a finite `k`-ECTF graph. -/
public theorem exists_finite_k_ectf (k : ℕ) (hk : 0 < k) :
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), IsKECTF G k := by
  sorry

/-- Theorem 1.2. For all positive integers `k` and `t`,
there exists a finite `(k, t)`-ECCF graph. -/
public theorem exists_finite_k_t_eccf (k t : ℕ) (hk : 0 < k) (ht : 0 < t) :
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), IsKTECCF G k t := by
  sorry

end ECCF.Proofs

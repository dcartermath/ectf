# Finite k-existentially complete triangle-free graphs for all k

This is the companion repository to the paper "Finite k-existentially complete triangle-free graphs for all k".

The file `ai.pdf` contains the original natural-language AI proof of Theorem 1.1 (existence of finite k-ECTF graphs for all k).

The folder `lean` contains Lean code for verifying the main theorems of the paper, Theorems 1.1 and 1.2. The file `lean/Statements.lean` contains the theorem statements with no proof, and the file `lean/Proofs.lean` provides proofs. One should check that the theorem statements correspond to the theorems claimed in the paper. The proofs follow the strategy presented in the (human-written) paper, where Lemma 2.2 and Theorem 2.3 are proved following Anbalagan et al. and Haight's papers, respectively.
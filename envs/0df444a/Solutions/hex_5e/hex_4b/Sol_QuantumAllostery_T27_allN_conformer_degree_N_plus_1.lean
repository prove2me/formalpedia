-- Prove2me | solution 1 for QuantumAllostery.T27_allN_conformer_degree_N_plus_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:13:51.498859+00:00
-- url     : https://prove2.me/submissions/ac7392c1-abb6-44e6-a7ee-df2dc756659b


theorem solution (N : Int) (_hN : 1 ≤ N) :
    N < N + 1 := by
  first
    | decide
    | omega
    | (intros; decide)
    | (intros; omega)
    | grind
    | (intros; simp only []; decide)
    | (simp only []; decide +kernel)
    | decide +kernel
    | (intros; grind)
    | (unfold c4Num c4Den; grind)
    | (unfold c4Den; decide)
    | (simp only [c4Num, c4Den]; decide)
    | (simp only [f55Num, f55Den]; decide)
    | (unfold c4Den; omega)
    | (subst_vars; grind)

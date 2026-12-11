-- Prove2me | solution 1 for QuantumAllostery.T18_Kstar_Keff_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:14:49.977104+00:00
-- url     : https://prove2.me/submissions/1ea7dda6-417a-4ce4-893b-7c19e05bf6b0


theorem solution (K gr gp : Int) :
    (K * gr + gp) + (K - 1) * gp = K * (gr + gp) := by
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

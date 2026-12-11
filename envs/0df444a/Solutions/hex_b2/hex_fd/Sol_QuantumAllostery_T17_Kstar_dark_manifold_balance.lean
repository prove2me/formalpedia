-- Prove2me | solution 1 for QuantumAllostery.T17_Kstar_dark_manifold_balance
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:14:29.067241+00:00
-- url     : https://prove2.me/submissions/6d4cf744-0519-4fb6-b22a-092deeb9388d


theorem solution (K gr gp : Int) :
    -(K * gr * ((K - 1) * gp)) + gp * (K - 1) * (K * gr + gp) - gp * ((K - 1) * gp) = 0 := by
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

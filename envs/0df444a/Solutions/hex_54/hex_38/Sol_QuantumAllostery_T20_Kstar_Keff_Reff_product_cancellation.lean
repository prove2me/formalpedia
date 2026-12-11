-- Prove2me | solution 1 for QuantumAllostery.T20_Kstar_Keff_Reff_product_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:13:57.750215+00:00
-- url     : https://prove2.me/submissions/3607e7fb-e31b-4a69-a207-9cfa1f0b0918


theorem solution (K gr gp Om : Int) :
    (K * (gr + gp)) * (4 * (Om * Om) * (K * gr + gp)) =
    (K * gr + gp) * (gr + gp) * (4 * K * (Om * Om)) := by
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

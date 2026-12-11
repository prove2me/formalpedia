-- Prove2me | solution 1 for QuantumEpigenetics.T29_yamanaka_threshold_positive
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:03:59.319776+00:00
-- url     : https://prove2.me/submissions/7415877c-f365-4bb9-b975-2fb0b166cedd


theorem solution (d kappa delta : Int)
    (hwin : 4 * (d - 1) * delta < d * kappa) :
    0 < d * kappa - 4 * (d - 1) * delta := by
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

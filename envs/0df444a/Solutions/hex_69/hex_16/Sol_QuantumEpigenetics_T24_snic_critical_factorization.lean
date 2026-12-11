-- Prove2me | solution 1 for QuantumEpigenetics.T24_snic_critical_factorization
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:04:04.198696+00:00
-- url     : https://prove2.me/submissions/407f72b4-0dab-4e63-8be6-9839280b72b1


theorem solution (w u v : Int) (hunit : u * u + v * v = 1) :
    -w * (1 + 2 * (u * v)) = -w * ((u + v) * (u + v)) := by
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

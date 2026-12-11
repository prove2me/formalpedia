-- Prove2me | solution 1 for QuantumEpigenetics.T27_zeno_angle_radius_consistency
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:04:01.838564+00:00
-- url     : https://prove2.me/submissions/c5bbe55a-cd4b-466a-872d-e6997a9b5d8e


theorem solution (s g w : Int) (hquad : s * s - g * s + w * w = 0) :
    g * s = s * s + w * w := by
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

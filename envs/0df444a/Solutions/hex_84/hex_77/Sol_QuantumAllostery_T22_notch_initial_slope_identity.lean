-- Prove2me | solution 1 for QuantumAllostery.T22_notch_initial_slope_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:13:55.793377+00:00
-- url     : https://prove2.me/submissions/4bc1c091-a27c-40a3-96ec-dd57a3ba2a2b


theorem solution (R al s12 : Int) :
    (1 + R) * (s12 - al * R) - R =
    -(R * R * al) - R * al + R * s12 - R + s12 := by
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

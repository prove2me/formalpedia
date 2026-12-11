-- Prove2me | solution 1 for QuantumAllostery.T10_p2_log_odds_doubling_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:14:37.859473+00:00
-- url     : https://prove2.me/submissions/eb13bdce-32f2-4086-afce-28bf5a3ba80f


theorem solution (c c0 c1 : Int) :
    2 * ((c + c0) * (c + c1)) - c * (2 * c + c0 + c1) =
    c * (c0 + c1) + 2 * (c0 * c1) := by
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

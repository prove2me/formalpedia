-- Prove2me | solution 1 for QuantumAllostery.T23_symmetric_notch_derivative_numerator
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:13:54.785319+00:00
-- url     : https://prove2.me/submissions/1f7bd3e5-06b8-4387-99a7-abc019206144


theorem solution (x R al : Int) :
    (2 * al * x + al) * (2 * al * (x * x) + (1 + 2 * al + R * al) * x + (1 + 2 * R)) -
    (al * (x * x) + al * x + R) * (4 * al * x + (1 + 2 * al + R * al)) =
    al * (R * al + 1) * (x * x) + 2 * al * x - (R * R * al + R - al) := by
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

-- Prove2me | solution 1 for QuantumAllostery.T12_p2_qmin_range_strict
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:14:35.196826+00:00
-- url     : https://prove2.me/submissions/974e5b5e-01b0-4015-8e6e-ecd1e221e461


theorem solution (R : Int) (hR : 0 < R) :
    2 * (1 + 2 * R) < 4 * (1 + R) ∧ 4 * (1 + R) < 4 * (1 + 2 * R) := by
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

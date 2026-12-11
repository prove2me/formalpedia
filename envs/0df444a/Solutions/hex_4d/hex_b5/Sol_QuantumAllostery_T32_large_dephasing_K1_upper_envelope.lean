-- Prove2me | solution 1 for QuantumAllostery.T32_large_dephasing_K1_upper_envelope
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:13:47.158901+00:00
-- url     : https://prove2.me/submissions/84a82d61-aee4-4d5a-adf8-7b75c90c0050


theorem solution (R : Int) (hR : 0 < R) :
    1 < 1 + R ∧ 1 < 1 + 2 * R := by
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

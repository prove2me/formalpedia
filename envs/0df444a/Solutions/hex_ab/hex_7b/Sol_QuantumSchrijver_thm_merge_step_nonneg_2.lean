-- Prove2me | solution 2 for QuantumSchrijver.thm_merge_step_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:42:30.455102+00:00
-- url     : https://prove2.me/submissions/dad8563b-0f14-4111-bf04-eafc74c47995

theorem solution (a b R S : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : R ≤ S) :
    0 ≤ a * b * (S - R) := by
  exact Int.mul_nonneg (Int.mul_nonneg ha hb) (Int.sub_nonneg.mpr hR)

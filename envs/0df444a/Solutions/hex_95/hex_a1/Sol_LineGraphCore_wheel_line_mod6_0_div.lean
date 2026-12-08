-- Prove2me | solution 1 for LineGraphCore.wheel_line_mod6_0_div
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:57:39.375751+00:00
-- url     : https://prove2.me/submissions/39e57eb6-ad5b-4264-bd28-e08eebe19dd6

theorem solution (r : Nat) (hr : 1 ≤ r) :
    2 ∣ 4 * r - 2 := by
  refine ⟨2 * r - 1, ?_⟩
  omega

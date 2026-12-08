-- Prove2me | solution 1 for LineGraphCore.wheel_line_odd_non3_div
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:56:43.93221+00:00
-- url     : https://prove2.me/submissions/29c290a1-ffd3-41cf-82f6-b1249fc98ea7

theorem solution (k : Nat) (hk : 2 ≤ k) :
    2 ∣ (2 * k + 1) - 3 := by
  refine ⟨k - 1, ?_⟩
  omega

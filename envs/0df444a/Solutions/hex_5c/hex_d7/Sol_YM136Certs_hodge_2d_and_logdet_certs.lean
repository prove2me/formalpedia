-- Prove2me | solution 1 for YM136Certs.hodge_2d_and_logdet_certs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:26:02.242919+00:00
-- url     : https://prove2.me/submissions/fd1525e0-34ea-4aa0-8434-28e24afde8a0

theorem solution :
    (1 + 3 == 4) = true ∧
    Nat.blt (361 * 359) (360 * 360) = true ∧
    Nat.blt (179 * 1) (15 * 12) = true := by
  exact ⟨rfl, rfl, rfl⟩

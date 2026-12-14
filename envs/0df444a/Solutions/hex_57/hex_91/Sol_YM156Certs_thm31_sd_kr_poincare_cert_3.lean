-- Prove2me | solution 3 for YM156Certs.thm31_sd_kr_poincare_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:20:29.042006+00:00
-- url     : https://prove2.me/submissions/0d93d23d-9a28-40da-9ce3-c053c271a910


set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    Nat.beq (2 * 2 * 2 * 4) (1 * 3 * 3 * 3 + 5) = true ∧
    Nat.beq (3 * 3 * 3 * 5) (2 * 4 * 4 * 4 + 7) = true ∧
    Nat.beq (4 * 4 * 4 * 6) (3 * 5 * 5 * 5 + 9) = true ∧
    Nat.beq (5 * 5 * 5 * 7) (4 * 6 * 6 * 6 + 11) = true ∧
    Nat.beq (3 * 5 + 1) (4 * 4) = true := by
  first | rfl | decide

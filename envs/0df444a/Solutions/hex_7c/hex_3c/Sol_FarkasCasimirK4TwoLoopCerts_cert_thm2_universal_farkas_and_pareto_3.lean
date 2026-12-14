-- Prove2me | solution 3 for FarkasCasimirK4TwoLoopCerts.cert_thm2_universal_farkas_and_pareto
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:18:13.248962+00:00
-- url     : https://prove2.me/submissions/e1bda8a0-6718-4ac0-a40f-12c2f5751bfd


set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    (Nat.blt 4 5 = true) ∧
    (Nat.blt (2236 * 2236) 5000000 = true) ∧
    (Nat.blt 4 11 = true) ∧
    (28 - 3 = 25) ∧
    (81 - 56 = 25) ∧
    (Nat.blt 25 (60 - 28) = true) := by
  first | rfl | decide

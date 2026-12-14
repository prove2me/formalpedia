-- Prove2me | solution 3 for YM134Certs.oh_so4_symanzik_vs_d4_v1_ratios
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:18:12.141379+00:00
-- url     : https://prove2.me/submissions/bf62b08a-28cc-4713-9fe5-74876355f6ba


set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    (25 * 1792 + 16 * 40 == 71 * 16 * 40) = true ∧
    (350 + 45 == 5 * 79) = true ∧
    (71 * 64 == 4544) = true ∧
    (1440 * 2 == 192 * 15) = true := by
  first | rfl | decide

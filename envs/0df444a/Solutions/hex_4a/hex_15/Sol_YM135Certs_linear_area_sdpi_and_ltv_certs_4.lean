-- Prove2me | solution 4 for YM135Certs.linear_area_sdpi_and_ltv_certs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:18:10.946251+00:00
-- url     : https://prove2.me/submissions/5cacb44d-ed68-49b9-bb61-6ff5ca7efa2f


set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    (4 * 10000 - 3 * 100 + 1 == 39701) = true ∧
    (99 * 99 * 99 == 970299) = true ∧
    (2 * 2 - 1 == 3) = true := by
  first | rfl | decide

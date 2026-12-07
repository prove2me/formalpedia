-- Prove2me | solution 1 for NonlinearChoiAndo.noether_gauge_averaging_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:18:12.03723+00:00
-- url     : https://prove2.me/submissions/a2d0acbd-788d-4a0f-8541-0b64bc494d84

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo in
theorem solution (m k : Int)
    (h1 : 0 ≤ m + k) (h2 : 0 ≤ m - k) : 0 ≤ m := by
  have hsum : 0 ≤ (m + k) + (m - k) := Int.add_nonneg h1 h2
  have h2m : (m + k) + (m - k) = 2 * m := by omega
  rw [h2m] at hsum
  omega

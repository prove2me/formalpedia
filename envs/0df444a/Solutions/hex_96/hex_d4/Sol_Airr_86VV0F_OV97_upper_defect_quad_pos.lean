-- Prove2me | solution 1 for Airr_86VV0F.OV97.upper_defect_quad_pos
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:59:54.076021+00:00
-- url     : https://prove2.me/submissions/d5d60f25-52a9-4a70-afe4-055887d18290

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n m : Int) (hm : 2 ≤ m) (hmn : m ≤ n - 2) :
    0 < 6 * (n * n) - 9 * (m * n) + 3 * (m * m) - 7 * n + m := by
  let d := n - m - 2
  have hd : 0 ≤ d := by unfold d; omega
  have hd2 := Int.mul_nonneg hd hd
  have hmd := Int.mul_nonneg (show 0 ≤ m by omega) hd
  have expand : 6 * (n * n) - 9 * (m * n) + 3 * (m * m) - 7 * n + m =
      6 * (d * d) + 3 * (m * d) + 17 * d + 10 := by
    unfold d
    grind
  rw [expand]
  omega

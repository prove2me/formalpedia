-- Prove2me | solution 2 for QuantumMetrologyGeometry.depolarizing_dual_symmetric_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:31:57.280914+00:00
-- url     : https://prove2.me/submissions/ef2183a0-d61e-4443-a0f4-c355da243060

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution (wk0 wk1 wl0 wl1 u v : Int) :
    let m00 := u
    let m01 := v
    let m10 := v
    let m11 := -u
    wl0 * ((wk0 - 2 * (m00 * wk0 + m01 * wk1))) +
    wl1 * ((wk1 - 2 * (m10 * wk0 + m11 * wk1))) +
    wk0 * ((wl0 + 2 * (m00 * wl0 + m01 * wl1))) +
    wk1 * ((wl1 + 2 * (m10 * wl0 + m11 * wl1))) =
    2 * (wk0 * wl0 + wk1 * wl1) := by
  dsimp only
  grind

-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.cert_L2_walsh_spectrum_and_inertia
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:36:18.070475+00:00
-- url     : https://prove2.me/submissions/c4a33539-7431-495d-88b4-c1f701d9f5e5

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
open HypercubeBirkhoffGapV3
theorem solution :
    kronEig 3 1 0 2 = 16 ∧ kronEig 3 1 1 2 = 8 ∧ kronEig 3 1 2 2 = 8 ∧ kronEig 3 1 3 2 = 4 ∧
    kronEig 1 3 0 2 = 16 ∧ kronEig 1 3 1 2 = -8 ∧ kronEig 1 3 2 2 = -8 ∧ kronEig 1 3 3 2 = 4 := by
  decide

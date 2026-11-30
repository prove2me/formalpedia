-- Prove2me | solution 1 for Eden.globalGrowthRate_five_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:01:43.207447+00:00
-- url     : https://prove2.me/submissions/7ccddeb9-0ad5-4e4b-89c3-15c5c145a9b7

import Definitions.hex_75.hex_89.Def_Eden_GlobalGrowthLimits
import Definitions.hex_ec.hex_e9.Def_Eden_FiniteTimeDimension
import Definitions.hex_7d.hex_85.Def_Eden_OrderedStationarySpectrum
import Definitions.hex_a5.hex_7a.Def_Eden_ExactGlobalGrowth
import Theorems.hex_36.hex_01.Thm_Eden_globalGrowthRate_five

set_option autoImplicit true
noncomputable section
open Set Filter Topology
open Eden
namespace Eden
theorem _root_.solution {c : ℝ} (hc : 4 < c) : globalGrowthRate c 5 < 0 := by
  rw [globalGrowthRate_five hc.le]
  linarith
end Eden

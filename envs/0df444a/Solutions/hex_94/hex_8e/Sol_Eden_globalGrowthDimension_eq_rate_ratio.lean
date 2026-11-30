-- Prove2me | solution 1 for Eden.globalGrowthDimension_eq_rate_ratio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:20:17.402019+00:00
-- url     : https://prove2.me/submissions/d8b774af-3fcc-4038-9966-9a22154aaed9

import Definitions.hex_a5.hex_7a.Def_Eden_ExactGlobalGrowth
import Definitions.hex_22.hex_5d.Def_Eden_LogarithmicInterpolation
import Definitions.hex_1a.hex_8b.Def_Eden_GlobalGrowthDimension
import Theorems.hex_d2.hex_3d.Thm_Eden_globalGrowthDimension_eq_target
import Theorems.hex_36.hex_01.Thm_Eden_globalGrowthRate_five
import Theorems.hex_02.hex_7e.Thm_Eden_globalGrowthRate_four


set_option autoImplicit true
noncomputable section
open Set
open Eden
namespace Eden
theorem _root_.solution {c : ℝ} (hc : 4 < c) :
    globalGrowthDimension c =
      4 + globalGrowthRate c 4 / (globalGrowthRate c 4 - globalGrowthRate c 5) := by
  rw [globalGrowthDimension_eq_target hc, globalGrowthRate_four hc.le, globalGrowthRate_five hc.le]
  congr 2
  ring
end Eden

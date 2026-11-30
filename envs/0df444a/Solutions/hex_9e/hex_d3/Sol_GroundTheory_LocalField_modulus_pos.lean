-- Prove2me | solution 1 for GroundTheory.LocalField.modulus_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T01:48:47.466685+00:00
-- url     : https://prove2.me/submissions/2d1f705b-c8ed-41b2-bea4-51fc178a9adc

import Mathlib
import Definitions.hex_1d.hex_84.Def_GroundTheory_LocalFields_PadicLogSeries
import Definitions.hex_44.hex_95.Def_GroundTheory_LocalFields_Uniqueness
import Definitions.hex_db.hex_90.Def_GroundTheory_LocalFields_SeparableClosureValuation
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Theorems.hex_61.hex_d1.Thm_GroundTheory_LocalField_one_lt_residueCard_nnreal
import Theorems.hex_12.hex_e8.Thm_GroundTheory_LocalField_modulus_of_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MeasureTheory Measure Topology Filter TopologicalSpace
open scoped WithZero NNReal ENNReal Pointwise
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
namespace GroundTheory.LocalField
theorem _root_.solution {x : K} (hx : x ≠ 0) : 0 < modulus x := by
  rw [modulus_of_ne_zero hx]
  exact zpow_pos (zero_lt_one.trans one_lt_residueCard_nnreal) _
end GroundTheory.LocalField

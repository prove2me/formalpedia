-- Prove2me | solution 2 for LevelStatements.Lv.blockSplit_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:51:49.172693+00:00
-- url     : https://prove2.me/submissions/8b23c112-6de2-43ef-ba45-2750a8828ce5

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
import Definitions.hex_4d.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EqZeroOfBlockSumEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Lv
open PowerSeries
variable {O : Type} [CommRing O]
theorem solution (m : ℕ) : powerSeriesBlockSplit m (0 : ℕ → O) = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp

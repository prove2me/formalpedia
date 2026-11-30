-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.power_series_dvr_factorisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:18:49.23726+00:00
-- url     : https://prove2.me/submissions/c6e8d860-c0a7-4f3d-9022-008aa6b422c9

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Theorems.hex_96.hex_eb.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_ramified_coefficient_chain_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs
open Formalism.BasicNotions
namespace Formalism.MainNotions.CrystallineLiftingInputs
theorem _root_.solution : PowerSeriesDVRFactorisation := by
  intro O _ _ _ l _ ϖ e h1 h2 h3 ε u hε hu b y t hb hy hmem
  exact Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.ramified_coefficient_chain_bounds.2.2.2.2.2.2.1 O l ϖ e h1 h2 h3 ε u hε hu b y t hb hy hmem
end Formalism.MainNotions.CrystallineLiftingInputs

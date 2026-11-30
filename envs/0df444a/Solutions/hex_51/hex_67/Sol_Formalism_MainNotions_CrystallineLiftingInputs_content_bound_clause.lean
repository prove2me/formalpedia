-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.content_bound_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:05:43.597041+00:00
-- url     : https://prove2.me/submissions/46f580be-a6df-47c9-a3f6-988e92691ba3

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Theorems.hex_85.hex_00.Thm_Formalism_MainNotions_CrystallineLiftingInputs_power_series_dvr_factorisation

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
theorem _root_.solution (D : D7) : adm17 D := power_series_dvr_factorisation
end Formalism.MainNotions.CrystallineLiftingInputs

-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.lower_slope_of_column_slope
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:25:53.377756+00:00
-- url     : https://prove2.me/submissions/1e976b95-29a9-4e95-a503-6c19cd4fd1ae

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_69.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_StdSlopeLow
import Definitions.hex_f7.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HookBound
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Theorems.hex_de.hex_04.Thm_Formalism_MainNotions_flipTwoThree_stdSlopeLow_holds
import Theorems.hex_02.hex_06.Thm_Formalism_MainNotions_flipTwoThree_hookBound_holds
import Theorems.hex_ac.hex_d1.Thm_Formalism_MainNotions_flipTwoThree_slopeLowerOpen_of_std_hook


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hC : ColSlopeEq D) : SlopeLowerOpenPart D := slopeLowerOpen_of_std_hook stdSlopeLow_holds hookBound_holds D hC
end Formalism.MainNotions.flipTwoThree

-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.family_third_bound_of_max_slope
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:58:06.233034+00:00
-- url     : https://prove2.me/submissions/61968d17-879d-4476-bab4-18c21c7bca89

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Theorems.hex_e9.hex_1f.Thm_Formalism_MainNotions_flipTwoThree_family_slope_bound_of_max_slope
import Theorems.hex_4e.hex_8a.Thm_Formalism_MainNotions_flipTwoThree_familySlopeMax_of_open
import Theorems.hex_02.hex_06.Thm_Formalism_MainNotions_flipTwoThree_hookBound_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (h : fam0 Fm SlopeMaxGiven) : ConclusionF6 Fm :=
  familySlopeMax_of_open Fm 4 (family_slope_bound_of_max_slope hookBound_holds Fm h)
end Formalism.MainNotions.flipTwoThree

-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.family_bound_of_period_theta_lowering
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:36:10.475767+00:00
-- url     : https://prove2.me/submissions/b39d6a8e-3f94-4c44-bfa7-23b83bd9e6dd

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Theorems.hex_0b.hex_e8.Thm_Formalism_MainNotions_flipTwoThree_family_first_bound_of_theta
import Theorems.hex_62.hex_48.Thm_Formalism_MainNotions_flipTwoThree_familyPropZ_first_of_admissible
import Theorems.hex_90.hex_ce.Thm_Formalism_MainNotions_flipTwoThree_stmtFP_holds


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
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (a1 : admF1 Fm) (a2 : admF2 Fm) (a6 : admF6 Fm) : FamilyEstimateFour Fm :=
  familyPropZ_first_of_admissible Fm a1 a2 (family_first_bound_of_theta Fm a2) (stmtFP_holds Fm a6)
end Formalism.MainNotions.flipTwoThree

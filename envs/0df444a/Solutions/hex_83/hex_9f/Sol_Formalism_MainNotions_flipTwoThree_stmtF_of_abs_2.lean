-- Prove2me | solution 2 for Formalism.MainNotions.flipTwoThree.stmtF_of_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T03:59:20.030237+00:00
-- url     : https://prove2.me/submissions/d8c0dde1-2332-4bf2-99d4-54fa251fa921

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Theorems.hex_38.hex_70.Thm_Formalism_MainNotions_flipTwoThree_colSlopeEq_of_abs
import Theorems.hex_6a.hex_49.Thm_Formalism_MainNotions_flipTwoThree_slopeMaxC_of_abs
import Theorems.hex_ab.hex_a3.Thm_Formalism_MainNotions_flipTwoThree_msCountF_holds
import Theorems.hex_f9.hex_bc.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_branching_link_all_families
import Theorems.hex_1c.hex_da.Thm_Formalism_MainNotions_flipTwoThree_familySlopeLowerOpen_of_std
import Theorems.hex_bd.hex_e8.Thm_Formalism_MainNotions_flipTwoThree_familySlopeMaxOpen_of_hook
import Theorems.hex_02.hex_06.Thm_Formalism_MainNotions_flipTwoThree_hookBound_holds
import Theorems.hex_de.hex_04.Thm_Formalism_MainNotions_flipTwoThree_stdSlopeLow_holds
import Theorems.hex_4c.hex_ff.Thm_Formalism_MainNotions_flipTwoThree_stmtF_of_open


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
theorem _root_.solution (hA : ColSlopeAbs) (hB : SlopeMaxAbs) {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : KudlaFamilyStatement Fm :=
  stmtF_of_open Fm 90 4 (by norm_num)
    ⟨msCountF_holds Fm, Formalism.L2.GlobalTheoryTheory.TraceIntegrality.branching_link_all_families eps Fm,
      familySlopeLowerOpen_of_std stdSlopeLow_holds hookBound_holds Fm ⟨0, fun _ _ _ _ => colSlopeEq_of_abs hA _⟩,
      familySlopeMaxOpen_of_hook hookBound_holds Fm ⟨0, fun _ _ _ _ => slopeMaxC_of_abs hB _⟩⟩
end Formalism.MainNotions.flipTwoThree

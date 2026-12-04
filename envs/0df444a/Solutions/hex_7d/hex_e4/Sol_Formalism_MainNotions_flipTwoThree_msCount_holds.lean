-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.msCount_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:29:33.350155+00:00
-- url     : https://prove2.me/submissions/f6b508c7-ea6f-46c9-bb6b-086765d9430e

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Theorems.hex_9f.hex_4d.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_coordCount_record
import Theorems.hex_1d.hex_71.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_msCount_of_frames
import Theorems.hex_6a.hex_9e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_shortFrame_record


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
theorem _root_.solution (D : D7) : MsCount D 90 :=
  Formalism.L2.GlobalTheoryTheory.TraceIntegrality.msCount_of_frames D 90 (by norm_num) fun u =>
    ⟨fun i hi => ⟨(Formalism.L2.GlobalTheoryTheory.TraceIntegrality.shortFrame_record D u).1 i hi,
        (Formalism.L2.GlobalTheoryTheory.TraceIntegrality.coordCount_record D u 90 (by norm_num)).1 i hi⟩,
      ⟨(Formalism.L2.GlobalTheoryTheory.TraceIntegrality.shortFrame_record D u).2,
        (Formalism.L2.GlobalTheoryTheory.TraceIntegrality.coordCount_record D u 90 (by norm_num)).2⟩⟩
end Formalism.MainNotions.flipTwoThree

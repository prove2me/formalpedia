-- Prove2me | solution 1 for GlobalTheory.T.FrameStatement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:10:19.699549+00:00
-- url     : https://prove2.me/submissions/41ca2bb2-3220-435a-a913-a6d8d5c46d34

import Mathlib
import Definitions.hex_f5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameStatement
import Definitions.hex_47.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LiftFrameEmbeddingBase
import Definitions.hex_c1.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameStatementStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_2f.hex_31.Thm_GlobalTheory_FrameOf_frameSt_of_smallSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : SmallSt → FrameSt := by
  first | exact @GlobalTheory.FrameOf.frameSt_of_smallSt | exact GlobalTheory.FrameOf.frameSt_of_smallSt | (intros; apply GlobalTheory.FrameOf.frameSt_of_smallSt <;> assumption)
end _root_.GlobalTheory.T

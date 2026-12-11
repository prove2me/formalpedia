-- Prove2me | solution 1 for GlobalTheory.LevelCharExp.chiAt_inRange_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-11T05:01:48.796895+00:00
-- url     : https://prove2.me/submissions/6320009b-d13c-42c0-b740-2cde6794dc7d

import Definitions.hex_3b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtSmallPlace
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_dd.hex_56.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SmallnessCondition
import Definitions.hex_c3.hex_24.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ExportSt
import Definitions.hex_4e.hex_17.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_Realised
import Definitions.hex_69.hex_8f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ChiAtInRange
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_10.hex_c7.Thm_Formalism_MainNotions_Pk_Closed_of_class
import Theorems.hex_b9.hex_71.Thm_GlobalTheory_BigTop_EvPt_of_forall
import Theorems.hex_17.hex_1e.Thm_GlobalTheory_BigTop_EventuallyAtPoints_of_forall
import Theorems.hex_12.hex_f3.Thm_GlobalTheory_LevelCharExp_expOf_pos
import Theorems.hex_72.hex_67.Thm_GlobalTheory_LevelCharExp_levEnv_chi_pow
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open scoped TensorProduct
set_option autoImplicit false
open GlobalTheory GlobalTheory.LevelCharExp
namespace GlobalTheory.LevelCharExp
theorem _root_.solution : _root_.GlobalTheory.ExpTie.InRangeAlt fun _ _ _ _ p j P _ w => SmallAt p j P w → ChiAt p j w := by
  unfold _root_.GlobalTheory.ExpTie.InRangeAlt _root_.GlobalTheory.BigOn.AtPtsAlt
  refine Formalism.MainNotions.Pk.Closed.of_class fun Fm _ _ => _root_.GlobalTheory.BigTop.EventuallyAtPoints.of_forall fun x hx i p _ _ j P W _ _ w _ _ _ => ?_
  refine ⟨expOf (p.R.datVt j (p.R.mu w)), expOf_pos _, fun κ => ?_⟩
  rw [← Units.val_pow_eq_pow_val]
  exact congrArg Units.val (levEnv_chi_pow _ _ _ κ)
end GlobalTheory.LevelCharExp

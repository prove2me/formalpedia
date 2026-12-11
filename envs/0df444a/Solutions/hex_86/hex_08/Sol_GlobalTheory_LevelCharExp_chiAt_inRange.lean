-- Prove2me | solution 1 for GlobalTheory.LevelCharExp.chiAt_inRange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-11T05:01:39.38148+00:00
-- url     : https://prove2.me/submissions/eb669fb8-0cee-477f-98a9-be169045ced0

import Definitions.hex_d5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassesAt
import Definitions.hex_3b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtSmallPlace
import Theorems.hex_12.hex_f3.Thm_GlobalTheory_LevelCharExp_expOf_pos
import Theorems.hex_72.hex_67.Thm_GlobalTheory_LevelCharExp_levEnv_chi_pow
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_10.hex_c7.Thm_Formalism_MainNotions_Pk_Closed_of_class
import Theorems.hex_b9.hex_71.Thm_GlobalTheory_BigTop_EvPt_of_forall
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open scoped TensorProduct
set_option autoImplicit false
open GlobalTheory GlobalTheory.LevelCharExp
namespace GlobalTheory.LevelCharExp
theorem _root_.solution : InRange fun _ _ _ _ p j P _ w => SmallAt p j P w → ChiAt p j w := by
  unfold InRange AtPts
  refine Formalism.MainNotions.Pk.Closed.of_class fun Fm _ _ => EvPt.of_forall fun x hx i p _ _ j P W _ _ w _ _ _ => ?_
  refine ⟨expOf (p.R.datVt j (p.R.mu w)), expOf_pos _, fun κ => ?_⟩
  rw [← Units.val_pow_eq_pow_val]
  exact congrArg Units.val (levEnv_chi_pow _ _ _ κ)
end GlobalTheory.LevelCharExp

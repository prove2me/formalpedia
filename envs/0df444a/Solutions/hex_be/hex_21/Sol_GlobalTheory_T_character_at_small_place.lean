-- Prove2me | solution 1 for GlobalTheory.T.character_at_small_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:34:32.296625+00:00
-- url     : https://prove2.me/submissions/523d805f-a8b0-44f8-b64e-e6671bff1ddd

import Mathlib
import Definitions.hex_3b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtSmallPlace
import Definitions.hex_d5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassesAt
import Definitions.hex_56.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtSmallPlaceStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_86.hex_08.Thm_GlobalTheory_LevelCharExp_chiAt_inRange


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : InRange fun _ _ _ _ p j P _ w => SmallAt p j P w → ChiAt p j w := by
  first | exact @GlobalTheory.LevelCharExp.chiAt_inRange | exact GlobalTheory.LevelCharExp.chiAt_inRange | (intros; apply GlobalTheory.LevelCharExp.chiAt_inRange <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.TameStab.tameSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:24:47.782571+00:00
-- url     : https://prove2.me/submissions/919b777c-cfa9-4b01-b6a4-0ec2d65957bf

import Mathlib
import Definitions.hex_d5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassesAt
import Definitions.hex_58.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NoOrderLOfCyclotomicIrreducible
import Definitions.hex_44.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CyclotomicIrreducibleOfNotDvdDiscr
import Definitions.hex_83.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameAtSmallPlace
import Theorems.hex_1e.hex_f2.Thm_GlobalTheory_TameStab_tameAt_of_smallAt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open scoped TensorProduct
open GlobalTheory GlobalTheory.TameStab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TameStab
theorem _root_.solution : InRange fun _ _ _ _ p j P _ w => SmallAt p j P w → TameAt p j w := by
  unfold GlobalTheory.ExpTie.InRange GlobalTheory.BigOn.AtPts Formalism.MainNotions.Closed GlobalTheory.BigTop.EvPt
  refine ⟨1, one_pos, fun eps _ _ => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩, fun Fm CH _ _ => ⟨0, fun x hx _ i p _ _ => ?_⟩⟩⟩
  intro j P W hD _ w _ _ hS
  exact tameAt_of_smallAt p j P w hD.Nr hS
end GlobalTheory.TameStab

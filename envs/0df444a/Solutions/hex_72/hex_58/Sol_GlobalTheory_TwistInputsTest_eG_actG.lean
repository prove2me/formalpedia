-- Prove2me | solution 1 for GlobalTheory.TwistInputsTest.eG_actG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:53:49.409133+00:00
-- url     : https://prove2.me/submissions/a4eed8e1-a6b5-4d71-b2a2-9c82efad789d

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_c2.hex_95.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_MemTypeSubspaceIffUnipotentCharacter
import Theorems.hex_09.hex_f5.Thm_GlobalTheory_TwistInputsTest_act_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistInputsTest
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
namespace GlobalTheory.TwistInputsTest
theorem _root_.solution (i : X.Tw) (j : ℕ) (b : Bool) (g : G0g N) (x : Y.Fm i j b) :
    eG Y i j b (Y.actG i j b g x) = Y.actG i j b g (eG Y i j b x) := by
  have he : eG Y i j b = act Y i j b (Y.eAlg i b) := rfl
  rw [he, ← act_single, ← act_single, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
    Y.eAlg_central]
end GlobalTheory.TwistInputsTest

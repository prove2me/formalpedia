-- Prove2me | solution 1 for GlobalTheory.TwistInputsTest.eG_on_irred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:10:21.952425+00:00
-- url     : https://prove2.me/submissions/ac621079-d9ec-4869-8c68-b4353ca2a8b6

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_c2.hex_95.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_MemTypeSubspaceIffUnipotentCharacter
import Theorems.hex_09.hex_f5.Thm_GlobalTheory_TwistInputsTest_act_single
import Theorems.hex_87.hex_48.Thm_GlobalTheory_TwistInputsTest_act_mem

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
theorem _root_.solution (i : X.Tw) (j : ℕ) (b : Bool) (W : Submodule (FractionRing (X.O i)) (Y.Fm i j b))
    (hW : GIrred Y i j b W) : (∀ x ∈ W, eG Y i j b x = x) ∨ (∀ x ∈ W, eG Y i j b x = 0) := by
  have he : eG Y i j b = act Y i j b (Y.eAlg i b) := rfl
  have hcomm : ∀ g x, eG Y i j b (Y.actG i j b g x) = Y.actG i j b g (eG Y i j b x) := by
    intro g x
    rw [he, ← act_single, ← act_single, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
      Y.eAlg_central]
  have hid : ∀ x, eG Y i j b (eG Y i j b x) = eG Y i j b x := by
    intro x
    rw [he, ← Module.End.mul_apply, ← map_mul, Y.eAlg_idem]
  obtain ⟨-, hst, hmin⟩ := hW
  rcases hmin (W ⊓ LinearMap.ker (eG Y i j b)) inf_le_left (fun g x hx =>
    ⟨hst g x hx.1, by
      have h2 : eG Y i j b x = 0 := hx.2
      show eG Y i j b _ = 0
      rw [hcomm, h2, map_zero]⟩) with h | h
  · left
    intro x hx
    have : x - eG Y i j b x ∈ W ⊓ LinearMap.ker (eG Y i j b) :=
      ⟨W.sub_mem hx (act_mem Y i j b W hst _ x hx), by
        show eG Y i j b _ = 0
        rw [map_sub, hid, sub_self]⟩
    rw [h, Submodule.mem_bot, sub_eq_zero] at this
    exact this.symm
  · right
    intro x hx
    rw [← h] at hx
    exact hx.2
end GlobalTheory.TwistInputsTest

-- Prove2me | solution 1 for UpperTheory.V.Loc.Thick.red_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:33:21.090512+00:00
-- url     : https://prove2.me/submissions/efb3440d-20c0-4667-b43a-e816dc2b46b6

import Mathlib
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.Thick
variable {Q E B : Type} [Field Q] [Field E] [CommRing B] [Algebra Q E] [Algebra Q B] [Algebra E B]
  [IsScalarTower Q E B] (π : B →ₐ[E] E)
variable {π}
variable (Q π)
namespace UpperTheory.V.Loc.Thick
theorem _root_.solution : Red π (π.toLinearMap.restrictScalars Q) fun f => f.restrictScalars Q where
  surj y := ⟨algebraMap E B y, by simp⟩
  smul a x := by simp
  ker x hx := by
    have := Submodule.smul_mem_smul (I := RingHom.ker π) (N := (⊤ : Submodule B B)) (r := x) (n := 1) hx trivial
    simpa using this
  form f j hf x := by
    change f (j * x) = f j * π x
    rw [mul_comm j, hf, mul_comm]
end UpperTheory.V.Loc.Thick

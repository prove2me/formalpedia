-- Prove2me | solution 1 for GlobalTheory.PinchDeg.elem_of_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:19:04.546307+00:00
-- url     : https://prove2.me/submissions/bae29e8b-b7ff-4d8f-8410-34870794e4c4

import Mathlib
import Definitions.hex_e3.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueFlatOverPullbackOfSubsingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PinchDeg
namespace GlobalTheory.PinchDeg
theorem _root_.solution {P R₁ R₂ R₀ : CommRingCat.{0}} {f₁ : P ⟶ R₁} {f₂ : P ⟶ R₂}
    {g₁ : R₁ ⟶ R₀} {g₂ : R₂ ⟶ R₀} (hP : IsPullback f₁ f₂ g₁ g₂) :
    (∀ x y, f₁.hom x = f₁.hom y → f₂.hom x = f₂.hom y → x = y) ∧
      ∀ a b, g₁.hom a = g₂.hom b → ∃ x, f₁.hom x = a ∧ f₂.hom x = b := by
  have H := (Types.isPullback_iff _ _ _ _).1 (hP.map (forget CommRingCat))
  exact ⟨fun x y hx hy ↦ H.2.1 x y ⟨hx, hy⟩, fun a b h ↦ H.2.2 a b h⟩
end GlobalTheory.PinchDeg

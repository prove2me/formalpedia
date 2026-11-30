-- Prove2me | solution 1 for GlobalTheory.Forms.exists_log_of_bimul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:32:18.55875+00:00
-- url     : https://prove2.me/submissions/5bbd56cb-4998-4ebb-89da-aeebe1254ca4

import Mathlib
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Theorems.hex_28.hex_8b.Thm_GlobalTheory_Forms_exists_balForms_log

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {O : Type*} [CommRing O] [StarRing O] {X : Type*} [AddCommGroup X] [Module O X]
namespace GlobalTheory.Forms
theorem _root_.solution {w : O} (hw : w + star w = 1) [Module.Finite O X]
    [Module.Projective O X] [Module.Free ℤ O] (t : X → X → ℂˣ)
    (h₂ : ∀ y x x', t y (x + x') = t y x * t y x') (hs : ∀ y x, t y x = t x y)
    (hb : ∀ (a : O) y x, t (a • y) x = t y (star a • x)) :
    ∃ T : X →ₗ[ℤ] X →ₗ[ℤ] ℂ, (∀ y x, T y x = T x y) ∧
      (∀ (a : O) y x, T (a • y) x = T y (star a • x)) ∧
      ∀ y x, (t y x : ℂ) = Complex.exp (2 * Real.pi * Complex.I * T y x) := by
  have h₁ : ∀ y y' x, t (y + y') x = t y x * t y' x := fun y y' x => by
    rw [hs, h₂, hs x, hs x]
  obtain ⟨T, hT, h⟩ := exists_balForms_log hw (τ := bilOfMul t h₁ h₂) ⟨hs, hb⟩
  exact ⟨T, hT.1, hT.2, h⟩
end GlobalTheory.Forms

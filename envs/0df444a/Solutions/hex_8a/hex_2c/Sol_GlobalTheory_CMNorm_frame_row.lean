-- Prove2me | solution 1 for GlobalTheory.CMNorm.frame_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:15:53.706811+00:00
-- url     : https://prove2.me/submissions/18d0687c-75c6-47b7-bacf-e3adf6f5c0b4

import Mathlib
import Definitions.hex_6e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecomposition
import Theorems.hex_f4.hex_74.Thm_GlobalTheory_CMNorm_map_smul_of_iota

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CMNorm
open Matrix
namespace GlobalTheory.CMNorm
theorem _root_.solution {A R Λ : Type} [CommRing A] [CommRing R] [CommRing Λ] [Algebra A R]
    (ι : Λ →+* R) (hspan : Submodule.span A (Set.range ι) = ⊤)
    {κ T₁ T : Type} [AddCommGroup T₁] [Module A T₁] [AddCommGroup T] [Module A T]
    (ρ₁ : Λ →+* Module.End A T₁) (ρ : Λ →+* Module.End A T) (φ : T₁ →ₗ[A] T)
    (hφ : ∀ a x, φ (ρ₁ a x) = ρ a (φ x))
    (f₁ : (Unit → R) ≃ₗ[A] T₁) (f : (κ → R) ≃ₗ[A] T)
    (hf₁ : ∀ a r, f₁ (ι a • r) = ρ₁ a (f₁ r)) (hf : ∀ a r, f (ι a • r) = ρ a (f r))
    (v : κ → R) (hv : f v = φ (f₁ 1)) (r : R) : f (r • v) = φ (f₁ (r • 1)) := by
  have h := map_smul_of_iota ι hspan (f.symm.toLinearMap ∘ₗ φ ∘ₗ f₁.toLinearMap)
    (fun a x => f.injective (by simp [hf, hf₁, hφ])) r 1
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  rw [← hv, f.symm_apply_apply] at h
  rw [← h, f.apply_symm_apply]
end GlobalTheory.CMNorm

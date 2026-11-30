-- Prove2me | solution 1 for GlobalTheory.CMNorm.lam_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:21:27.890243+00:00
-- url     : https://prove2.me/submissions/7d35138b-bc73-475e-a143-d192b4cd9188

import Mathlib
import Definitions.hex_6e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecomposition
import Theorems.hex_c5.hex_0f.Thm_GlobalTheory_CMNorm_invol
import Theorems.hex_f3.hex_ef.Thm_GlobalTheory_CMNorm_unit_vec
import Theorems.hex_60.hex_07.Thm_GlobalTheory_CMNorm_lam_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CMNorm
variable {A R Λ : Type} [CommRing A] [CommRing R] [CommRing Λ] [Algebra A R]
variable (ι : Λ →+* R) (hspan : Submodule.span A (Set.range ι) = ⊤) (c : Λ →+* Λ)
    (cR : R →ₐ[A] R) (hc : ∀ a, cR (ι a) = ι (c a)) (hcc : ∀ a, c (c a) = a)
    {T₁ : Type} [AddCommGroup T₁] [Module A T₁] (ρ₁ : Λ →+* Module.End A T₁)
    (e₁ : LinearMap.BilinForm A T₁) (he₁ : Function.Bijective e₁)
    (hadj₁ : ∀ a x y, e₁ (ρ₁ a x) y = e₁ x (ρ₁ (c a) y))
    (f₁ : (Unit → R) ≃ₗ[A] T₁) (hf₁ : ∀ a r, f₁ (ι a • r) = ρ₁ a (f₁ r))
include hspan hc hcc hadj₁ hf₁
include he₁
namespace GlobalTheory.CMNorm
theorem _root_.solution (g : R →ₗ[A] A) : ∃ t, ∀ r, g r = lam e₁ f₁ (r * t) := by
  obtain ⟨x, hx⟩ := he₁.2 ((g.comp cR.toLinearMap).comp
    ((LinearMap.proj () : (Unit → R) →ₗ[A] R).comp f₁.symm.toLinearMap))
  refine ⟨f₁.symm x (), fun r => ?_⟩
  have hx' : x = f₁ (f₁.symm x () • (1 : Unit → R)) := by
    rw [← unit_vec, f₁.apply_symm_apply]
  have := LinearMap.congr_fun hx (f₁ (cR r • (1 : Unit → R)))
  rw [hx', lam_pair ι hspan c cR hc hcc ρ₁ e₁ hadj₁ f₁ hf₁, invol ι hspan c cR hc hcc] at this
  simpa [invol ι hspan c cR hc hcc] using this.symm
end GlobalTheory.CMNorm

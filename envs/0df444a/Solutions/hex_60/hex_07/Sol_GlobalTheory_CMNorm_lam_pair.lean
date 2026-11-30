-- Prove2me | solution 1 for GlobalTheory.CMNorm.lam_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:08:28.452169+00:00
-- url     : https://prove2.me/submissions/7d84effa-f6ed-4b7b-8aa1-983716bb0f90

import Mathlib
import Definitions.hex_6e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecomposition
import Theorems.hex_c5.hex_0f.Thm_GlobalTheory_CMNorm_invol
import Theorems.hex_a9.hex_43.Thm_GlobalTheory_CMNorm_adj
import Theorems.hex_88.hex_29.Thm_GlobalTheory_CMNorm_lam_apply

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
namespace GlobalTheory.CMNorm
theorem _root_.solution (t s : R) :
    e₁ (f₁ (t • (1 : Unit → R))) (f₁ (s • 1)) = lam e₁ f₁ (cR s * t) := by
  rw [lam_apply, ← smul_smul, adj ι hspan c cR hc ρ₁ e₁ hadj₁ f₁ hf₁ (cR s) (t • 1) 1, invol ι hspan c cR hc hcc]
end GlobalTheory.CMNorm

-- Prove2me | solution 1 for GlobalTheory.CMNorm.lam_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:21:25.817415+00:00
-- url     : https://prove2.me/submissions/b8580a2c-79a3-4af0-87ee-c26143fd5fd2

import Mathlib
import Definitions.hex_6e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecomposition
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
theorem _root_.solution (t : R) (h : ∀ r, lam e₁ f₁ (r * t) = 0) : t = 0 := by
  have h0 : e₁ (f₁ (t • (1 : Unit → R))) = 0 := by
    ext z
    rw [← f₁.apply_symm_apply z, unit_vec (f₁.symm z), lam_pair ι hspan c cR hc hcc ρ₁ e₁ hadj₁ f₁ hf₁, h]
    simp
  have h1 : f₁ (t • (1 : Unit → R)) = 0 := he₁.1 (by rw [h0, map_zero])
  have h2 : t • (1 : Unit → R) = 0 := by simpa using h1
  simpa using congrFun h2 ()
end GlobalTheory.CMNorm

-- Prove2me | solution 1 for GlobalTheory.CMNorm.adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:57:50.592405+00:00
-- url     : https://prove2.me/submissions/f4b8fd3f-734d-470a-ab5a-2285b3aec8c1

import Mathlib
import Definitions.hex_6e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecomposition
import Theorems.hex_46.hex_d5.Thm_GlobalTheory_CMNorm_span_ind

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
variable {A R Λ : Type} [CommRing A] [CommRing R] [CommRing Λ] [Algebra A R]
namespace GlobalTheory.CMNorm
theorem _root_.solution (ι : Λ →+* R) (hspan : Submodule.span A (Set.range ι) = ⊤) (c : Λ →+* Λ)
    (cR : R →ₐ[A] R) (hc : ∀ a, cR (ι a) = ι (c a))
    {κ T : Type} [AddCommGroup T] [Module A T] (ρ : Λ →+* Module.End A T)
    (e : LinearMap.BilinForm A T) (hadj : ∀ a x y, e (ρ a x) y = e x (ρ (c a) y))
    (f : (κ → R) ≃ₗ[A] T) (hf : ∀ a r, f (ι a • r) = ρ a (f r)) (r : R) (x y : κ → R) :
    e (f (r • x)) (f y) = e (f x) (f (cR r • y)) := by
  refine span_ind ι hspan (p := fun r => e (f (r • x)) (f y) = e (f x) (f (cR r • y)))
    (by simp) ?_ ?_ ?_ r
  · intro u v hu hv; simp [add_smul, hu, hv]
  · intro a u hu; simp [smul_assoc, hu]
  · intro a; rw [hf, hadj, hc, hf]
end GlobalTheory.CMNorm

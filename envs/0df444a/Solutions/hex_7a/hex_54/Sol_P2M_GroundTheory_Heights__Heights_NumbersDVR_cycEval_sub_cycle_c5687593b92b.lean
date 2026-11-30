-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_sub_cycle_c5687593b92b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:51:19.84608+00:00
-- url     : https://prove2.me/submissions/4a0cba07-b2b7-459f-8586-a067b64feb69

import Mathlib
import Definitions.hex_54.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberExpansionIndependence
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
variable {K : Type*} {ι : K → Type*} {R : Type*} [CommRing R]
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution (n Z₁ Z₂ : Ideal (MRing ι R) → ℤ) (h₁ : (Function.support Z₁).Finite)
    (h₂ : (Function.support Z₂).Finite) :
    cycEval n Z₁ - cycEval n Z₂ = cycEval n (Z₁ - Z₂) := by
  have h₃ : (Function.support (Z₁ - Z₂)).Finite :=
    (h₁.union h₂).subset (Function.support_sub Z₁ Z₂)
  let S := h₁.toFinset ∪ h₂.toFinset
  have e : ∀ Z : Ideal (MRing ι R) → ℤ, Function.support Z ⊆ S → cycEval n Z = ∑ W ∈ S, Z W * n W := by
    intro Z hZS
    unfold cycEval
    refine finsum_eq_sum_of_support_subset _ fun W hW => hZS (Function.support_mul_subset_left _ _ hW)
  have s₁ : Function.support Z₁ ⊆ S := fun W hW => by simp [S, hW]
  have s₂ : Function.support Z₂ ⊆ S := fun W hW => by simp [S, hW]
  rw [e Z₁ s₁, e Z₂ s₂, e (Z₁ - Z₂) ((Function.support_sub Z₁ Z₂).trans (Set.union_subset s₁ s₂)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun W _ => ?_
  simp only [Pi.sub_apply]
  ring
end GroundTheory.Heights₂.Heights.NumbersDVR

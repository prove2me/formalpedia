-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.pushWeight_add_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:40:27.329548+00:00
-- url     : https://prove2.me/submissions/e39bee0c-5f39-4e53-b65e-fc9a08603610

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Theorems.hex_c3.hex_a9.Thm_SumsDifferences_CoupledEntropy_support_subset_image_of_pushWeight

set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution {α β : Type*} {Ω₁ : Finset α} {Ω₂ : Finset β}
    {w₁ : α → ℝ} {w₂ : β → ℝ} {F₁ : α → G} {F₂ : β → G} {h₁ h₂ : AddMonoidAlgebra ℝ G}
    (hw₁ : ∀ u, pushWeight Ω₁ w₁ F₁ u = h₁.coeff u) (hw₂ : ∀ v, pushWeight Ω₂ w₂ F₂ v = h₂.coeff v)
    (z : G) :
    pushWeight (Ω₁ ×ˢ Ω₂) (productLaw w₁ w₂) (fun ω => F₁ ω.1 + F₂ ω.2) z = (h₁ * h₂).coeff z := by
  classical
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  have step1 : pushWeight (Ω₁ ×ˢ Ω₂) (productLaw w₁ w₂) (fun ω => F₁ ω.1 + F₂ ω.2) z
      = ∑ i ∈ Ω₁, w₁ i * h₂.coeff (-F₁ i + z) := by
    simp only [pushWeight, productLaw]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hw₂, pushWeight, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hc : F₁ i + F₂ j = z
    · have hc' : F₂ j = -F₁ i + z := by rw [← hc]; abel
      simp [hc']
    · have hc' : ¬ F₂ j = -F₁ i + z := fun h => hc (by rw [h]; abel)
      simp [hc, hc']
  have step2 : ∑ i ∈ Ω₁, w₁ i * h₂.coeff (-F₁ i + z) = ∑ u ∈ Ω₁.image F₁, h₁.coeff u * h₂.coeff (-u + z) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := F₁) (t := Ω₁.image F₁)
      (fun i hi => Finset.mem_image_of_mem F₁ hi)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← hw₁ u, pushWeight, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [step1, step2]
  refine (Finset.sum_subset (support_subset_image_of_pushWeight hw₁) fun u _ hu => ?_).symm
  rw [Finsupp.notMem_support_iff.mp hu, zero_mul]
end SumsDifferences.CoupledEntropy

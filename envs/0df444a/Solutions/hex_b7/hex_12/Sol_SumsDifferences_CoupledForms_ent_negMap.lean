-- Prove2me | solution 1 for SumsDifferences.CoupledForms.ent_negMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:15:04.971785+00:00
-- url     : https://prove2.me/submissions/05f49b86-0983-4144-a9dc-f157c8237649

module
public import Mathlib
public import Definitions.hex_ba.hex_62.Def_SumDifference_ThetaTwoCopyLemma
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
public import Theorems.hex_4f.hex_94.Thm_SumsDifferences_CoupledForms_negMap_apply_neg
public import Theorems.hex_88.hex_c3.Thm_SumsDifferences_CoupledEntropy_entropy_eq_ent_of_subset


set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledForms
open CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution (f : AddMonoidAlgebra ℝ G) : ent (negMap f) = ent f := by
  have hsub : (negMap f).coeff.support ⊆ f.coeff.support.image (fun x => -x) := by
    intro z hz
    rw [Finsupp.mem_support_iff] at hz
    refine Finset.mem_image.mpr ⟨-z, ?_, neg_neg z⟩
    rw [Finsupp.mem_support_iff, ← negMap_apply_neg f (-z), neg_neg]
    exact hz
  rw [← entropy_eq_ent_of_subset hsub]
  unfold ent entropy
  rw [Finset.sum_image (fun a _ b _ h => neg_injective h)]
  exact Finset.sum_congr rfl fun y _ => by rw [negMap_apply_neg]
end SumsDifferences.CoupledForms

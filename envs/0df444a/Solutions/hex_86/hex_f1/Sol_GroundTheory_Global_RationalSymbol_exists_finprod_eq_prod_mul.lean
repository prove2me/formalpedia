-- Prove2me | solution 1 for GroundTheory.Global.RationalSymbol.exists_finprod_eq_prod_mul
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:40:50.608127+00:00
-- url     : https://prove2.me/submissions/34c4d1f1-f9cc-4905-8208-bdeeedd8f12a

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{ι G : Type*} [CommGroup G] (H : Subgroup G) {f : ι → G}
    (hf : (Function.mulSupport f).Finite) (T : Finset ι) (hT : ∀ i ∉ T, f i ∈ H) :
    ∃ h ∈ H, ∏ᶠ i, f i = (∏ i ∈ T, f i) * h := by
  classical
  set S := hf.toFinset with hS
  refine ⟨∏ i ∈ S \ T, f i, Subgroup.prod_mem H (fun i hi => hT i (Finset.mem_sdiff.mp hi).2), ?_⟩
  have hsub : Function.mulSupport f ⊆ ↑(T ∪ S) := by
    intro i hi; simp [hS, hi]
  rw [finprod_eq_prod_of_mulSupport_subset f hsub]
  rw [← Finset.union_sdiff_self_eq_union, Finset.prod_union Finset.disjoint_sdiff]

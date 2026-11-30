-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_BirationalJoin_fnField_le_closure_chartRing_2b6824351a4a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:23:12.237016+00:00
-- url     : https://prove2.me/submissions/a1349a67-d9fe-422e-a2eb-41850fcd79fc

import Mathlib
import Definitions.hex_7a.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitLine
import Definitions.hex_69.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinBirationalJoin
import Theorems.hex_dd.hex_04.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BirationalJoin_segreVec_update_3762d61b9f62

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (chartRing)
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (joinCoord fnField)
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] {ι : K → Type} {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type}
namespace GroundTheory.Heights₂.Heights.NumbersDVR
namespace BirationalJoin
theorem _root_.solution (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k)
    (hc : segreVec y c ≠ 0) :
    fnField O y ≤ Subfield.closure (chartRing O (segreVec y) c : Set Ω) := by
  classical
  refine Subfield.closure_le.mpr ?_
  rintro x (⟨a, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩)
  · exact Subfield.subset_closure (Subalgebra.algebraMap_mem _ a)
  · have hk : y ⟨k, c k⟩ ≠ 0 := Finset.prod_ne_zero_iff.mp hc k (Finset.mem_univ k)
    set P := ∏ l ∈ Finset.univ \ {k}, y ⟨l, c l⟩ with hP
    have hcP : segreVec y c = y ⟨k, c k⟩ * P := by
      have h := BirationalJoin.segreVec_update y c k (c k)
      rwa [Function.update_eq_self] at h
    have hP0 : P ≠ 0 := by
      intro h0
      apply hc
      rw [hcP, h0, mul_zero]
    have hmem : ∀ m : ι k, segreVec y (Function.update c k m) / segreVec y c ∈
        Subfield.closure (chartRing O (segreVec y) c : Set Ω) := fun m =>
      Subfield.subset_closure (Algebra.subset_adjoin ⟨Function.update c k m, rfl⟩)
    have key : y ⟨k, i⟩ / y ⟨k, j⟩ = (segreVec y (Function.update c k i) / segreVec y c) /
        (segreVec y (Function.update c k j) / segreVec y c) := by
      rw [div_div_div_cancel_right₀ hc, BirationalJoin.segreVec_update,
        BirationalJoin.segreVec_update, mul_div_mul_right _ _ hP0]
    show y ⟨k, i⟩ / y ⟨k, j⟩ ∈ _
    rw [key]
    exact Subfield.div_mem _ (hmem i) (hmem j)
end BirationalJoin
end GroundTheory.Heights₂.Heights.NumbersDVR

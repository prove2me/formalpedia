-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_exists_elim_homog_f69c8a27877a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:20:57.195544+00:00
-- url     : https://prove2.me/submissions/5c904bac-983e-4634-ac0a-54473a6b189b

import Mathlib
import Definitions.hex_34.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsFurtherRest
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg
import Definitions.hex_6e.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PLocRingPow
import Definitions.hex_7e.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PProjBundleMultiHomogGrad
import Definitions.hex_9b.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogOfPullWeight
import Theorems.hex_6d.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_rename_component_74bf7efb0e1c
import Theorems.hex_4c.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_exists_elim_cc065c4435ed
import Theorems.hex_1c.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiHomog_iff_c75df70a60fa
import Theorems.hex_65.hex_61.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_component_mem_f04e3a930347
import Theorems.hex_32.hex_64.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_coordProd_8cb4f1e2e87b
import Theorems.hex_f4.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_mul_92fa4aba8533
import Theorems.hex_a8.hex_84.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_pow_d8f8cabc5022
import Theorems.hex_6d.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Inter_LocRingPow_component_mem_5ccd5932e898
import Theorems.hex_47.hex_32.Thm_P2M_GroundTheory_Heights__Heights_Inter_LocRingPow_component_mul_right_0c0b5ca4a739
import Theorems.hex_05.hex_79.Thm_P2M_GroundTheory_Heights__Heights_Inter_LocRingPow_isMultiHomog_iff_06eee657011e
import Theorems.hex_7b.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_mul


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.Inter.PullbackElimination
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
namespace GroundTheory.Heights₂.Heights.Inter.PullbackElimination
theorem _root_.solution {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')} {P' : Ideal (MRing ι')} {n : ℕ}
    (hv : IsBlockMap κ v) (hP' : IsArithVar P' (n + 1)) (hQ : IsArithVar (imageZ v P') (n + 1))
    {g : MRing ι'} {d : K' → ℕ} (hg : IsMultiHomog g d) (hgP : g ∉ P')
    (c : ∀ k', ι' k') (hc : ∀ k', (X ⟨k', c k'⟩ : MRing ι') ∉ P') :
    ∃ (r : ℕ) (a : ℕ → MRing ι) (D : K' → ℕ), a 0 ∉ imageZ v P' ∧
      IsWeightedHomogeneous (pullWeight v) (a 0) D ∧
      ∑ i ∈ Finset.range (r + 1),
        rename v (a i) * (g ^ i * (∏ k', (X ⟨k', c k'⟩ : MRing ι') ^ d k') ^ (r - i)) ∈ P' := by
  classical
  obtain ⟨r, a, ha0, hE⟩ := exists_elim hv hP' hQ hg hgP c hc
  obtain ⟨D, hD⟩ : ∃ D, weightedHomogeneousComponent (pullWeight v) D (a 0) ∉ imageZ v P' := by
    by_contra h
    push_neg at h
    apply ha0
    rw [← sum_weightedHomogeneousComponent (w := pullWeight v) (φ := a 0),
      finsum_eq_sum _ (weightedHomogeneousComponent_finsupp _)]
    exact Ideal.sum_mem _ fun D _ => h D
  refine ⟨r, fun i => weightedHomogeneousComponent (pullWeight v) D (a i), D, hD,
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  have hmem := LocRingPow.component_mem hP'.2.1.2.1 hE (D + r • d)
  convert hmem using 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hgi : IsWeightedHomogeneous (LocRingPow.multiDegWeight ι')
      (g ^ i * (∏ k', (X ⟨k', c k'⟩ : MRing ι') ^ d k') ^ (r - i)) (r • d) := by
    have h1 := AvoidRing.isMultiHomog_mul (AvoidRing.isMultiHomog_pow hg i)
      (AvoidRing.isMultiHomog_pow (AvoidRing.isMultiHomog_coordProd (R := ℤ) (ι := ι') c d) (r - i))
    rw [← add_smul, Nat.add_sub_cancel' hi'] at h1
    exact LocRingPow.isMultiHomog_iff.mp h1
  rw [LocRingPow.component_mul_right hgi, rename_component]
end GroundTheory.Heights₂.Heights.Inter.PullbackElimination

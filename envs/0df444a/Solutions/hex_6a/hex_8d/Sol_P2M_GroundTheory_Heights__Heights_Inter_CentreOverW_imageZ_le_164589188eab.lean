-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_CentreOverW_imageZ_le_164589188eab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:51:37.749577+00:00
-- url     : https://prove2.me/submissions/5ba91e9c-7385-4c30-8719-2fde01cc8be4

import Mathlib
import Definitions.hex_5a.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StCentreOverW
import Definitions.hex_9b.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogOfPullWeight
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PCentreOverW
import Theorems.hex_d5.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_Inter_CentreOverW_imageZ_isRelevant_35c80f2539ab
import Theorems.hex_65.hex_61.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_component_mem_f04e3a930347
import Theorems.hex_6d.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Inter_LocRingPow_component_mem_5ccd5932e898
import Theorems.hex_a9.hex_97.Thm_P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_isMultiHomog_of_pullWeight_7055f7288bee
import Theorems.hex_6d.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_Inter_PullbackElimination_rename_component_74bf7efb0e1c
import Theorems.hex_07.hex_97.Thm_P2M_GroundTheory_Heights__Heights_Inter_exists_form_notMem_9e34f112a8d3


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 PullbackElimination
open GroundTheory.Heights₂.Heights.Inter.CentreOverW
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
namespace GroundTheory.Heights₂.Heights.Inter.CentreOverW
theorem _root_.solution {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')} (hv : IsBlockMap κ v)
    {P' : Ideal (MRing ι')} [P'.IsPrime] {W : Ideal (MRing ι)} (hQW : imageZ v P' ≤ W)
    (R : ValuationSubring (FractionRing (MRing ι' ⧸ P')))
    (hR : ∀ a ∈ locRing (imageZ v P') W, fracMapZ v P' a ∈ R) {y : Ideal (MRing ι')}
    (hy : IsValCentre P' R y) : imageZ v y ≤ W := by
  classical
  obtain ⟨hyM, hP'y, hcen⟩ := hy
  have := hyM.1
  have := imageZ_isPrime_of_prime v P'
  intro a ha
  by_contra haW
  obtain ⟨D, hDW⟩ : ∃ D : K' → ℕ, weightedHomogeneousComponent (pullWeight v) D a ∉ W := by
    by_contra h
    push Not at h
    apply haW
    rw [← sum_weightedHomogeneousComponent (w := pullWeight v) (φ := a),
      finsum_eq_sum _ (weightedHomogeneousComponent_finsupp a)]
    exact Ideal.sum_mem _ fun D _ => h D
  set c := weightedHomogeneousComponent (pullWeight v) D a with hcdef
  have hcy : rename v c ∈ y := by
    rw [hcdef, rename_component]
    exact LocRingPow.component_mem hyM.2.1 ha D
  have hc : IsMultiHomog c (fun k => D (κ k)) :=
    isMultiHomog_of_pullWeight hv (weightedHomogeneousComponent_isWeightedHomogeneous _ _)
  obtain ⟨u, hu, huy⟩ := exists_form_notMem (imageZ_isRelevant hv hyM.2.2) (imageZ_isPrime_of_prime v y)
    (fun k => D (κ k))
  have hcQ : c ∉ imageZ v P' := fun h => hDW (hQW h)
  have hcnz : Ideal.Quotient.mk (imageZ v P') c ∈ nonZeroDivisors (MRing ι ⧸ imageZ v P') :=
    mem_nonZeroDivisors_of_ne_zero (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  have hmem := hR _ (Subring.subset_closure ⟨u, c, _, hcnz, hDW, hu, hc, rfl⟩)
  rw [IsFractionRing.mk'_eq_div, map_div₀, fracMapZ_algebraMap, fracMapZ_algebraMap] at hmem
  have h2 := ((hcen _ _ _ (rename_isMultiHomog hv hc) (rename_isMultiHomog hv hu) huy).2).mp hcy
  have hne : ∀ g, g ∉ P' → algebraMap (MRing ι' ⧸ P') (FractionRing (MRing ι' ⧸ P'))
      (Ideal.Quotient.mk P' g) ≠ 0 := fun g hg => by
    rwa [Ne, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hc0 := hne (rename v c) (fun h => hcQ h)
  have hu0 := hne (rename v u) (fun h => huy (hP'y h))
  rw [ValuationSubring.mem_nonunits_iff] at h2
  have h3 := (R.valuation_le_one_iff _).mpr hmem
  have h4 := mul_lt_one_of_lt_of_le h2 h3
  rw [← map_mul, div_mul_div_cancel₀ hu0, div_self hc0, map_one] at h4
  exact lt_irrefl _ h4
end GroundTheory.Heights₂.Heights.Inter.CentreOverW

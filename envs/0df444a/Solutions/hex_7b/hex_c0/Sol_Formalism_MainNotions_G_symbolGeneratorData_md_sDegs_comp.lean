-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.md_sDegs_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:02:48.43214+00:00
-- url     : https://prove2.me/submissions/4924000f-fa8b-46b9-82dd-39889a1a6325

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_4c.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_MdWeightMapDomain
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_27.hex_ef.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_mem_multidegree_filter
import Theorems.hex_c4.hex_5b.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_twist_substitution_weighted_homog
import Theorems.hex_63.hex_77.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_weight_eq_multidegree_fun


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {R : Type} [CommRing R] {ι ι' : Type} {n : ℕ}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution [Fintype ι] (LL : Letters ι) (S : Set ι) (jj : Fin n) (G : MvPolynomial (ι × Fin n) R)
    (d : ι → ℕ) : sDegs LL S jj (multidegreeComponent d G) ⊆ sDegs LL S jj G := by
  intro z hz
  unfold sDegs at hz ⊢
  rw [Finset.mem_biUnion] at hz ⊢
  obtain ⟨m', hm', hz'⟩ := hz
  have hWH : IsWeightedHomogeneous letterWeight (twistSub LL S jj (multidegreeComponent d G)) d := by
    unfold multidegreeComponent
    rw [map_sum]
    apply IsWeightedHomogeneous.sum
    intro m hm
    have h := twist_substitution_weighted_homog LL S jj m (G.coeff m)
    rwa [weight_eq_multidegree_fun, mem_multidegree_filter G d m hm] at h
  have hwt : Finsupp.weight letterWeight m' = d := hWH (mem_support_iff.1 hm')
  have hsplit : G = multidegreeComponent d G +
      ∑ m ∈ G.support.filter (fun m => ¬ (fun i => multideg m i) = d), monomial m (G.coeff m) := by
    unfold multidegreeComponent
    rw [Finset.sum_filter_add_sum_filter_not]
    exact G.support_sum_monomial_coeff.symm
  have key : (twistSub LL S jj (multidegreeComponent d G)).coeff m' = (twistSub LL S jj G).coeff m' := by
    conv_rhs => rw [hsplit]
    rw [map_add, coeff_add, map_sum, coeff_sum, Finset.sum_eq_zero, add_zero]
    intro m hm
    apply (twist_substitution_weighted_homog LL S jj m (G.coeff m)).coeff_eq_zero
    intro h
    apply (Finset.mem_filter.1 hm).2
    rw [← weight_eq_multidegree_fun, ← h, hwt]
  refine ⟨m', ?_, key ▸ hz'⟩
  rw [mem_support_iff] at hm' ⊢
  rwa [← key]
end Formalism.MainNotions.G.symbolGeneratorData

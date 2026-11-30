-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CExt.isClosed_prMap_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:05:05.513989+00:00
-- url     : https://prove2.me/submissions/87a6b056-c274-422c-ac56-7f440bbd331b

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_b8.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariant
import Definitions.hex_47.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsHermLineOfLocalSmooth
import Theorems.hex_4a.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_exists_normalize
import Theorems.hex_35.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_isCompact_unitBlocks
import Theorems.hex_f0.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_prMap_continuousAt
import Theorems.hex_1f.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_prMap_smul
import Theorems.hex_8b.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_unitBlocks_subset
import Theorems.hex_98.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mcPts_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GlobalTheory.CompanionTheory.Ar.PB.CExt
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth Topology Filter Set
open scoped Manifold
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.CExt
theorem _root_.solution {P : Ideal (MRing ι)} (hP : IsMultiHomogIdeal P) :
    IsClosed (prMap '' mcPts P) := by
  have hA : IsClosed {z : (Σ k, ι k) → ℂ | ∀ f ∈ P, eval z (map (Int.castRingHom ℂ) f) = 0} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun f => isClosed_iInter fun _ =>
      isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
  have hC := (isCompact_unitBlocks (K := K) (ι := ι)).inter_right hA
  have hcont : ContinuousOn (prMap (K := K) (ι := ι)) (unitBlocks K ι ∩
      {z | ∀ f ∈ P, eval z (map (Int.castRingHom ℂ) f) = 0}) := fun z hz =>
    (prMap_continuousAt (unitBlocks_subset hz.1)).continuousWithinAt
  convert (hC.image_of_continuousOn hcont).isClosed using 1
  ext m
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨c, hc, hu⟩ := exists_normalize (K := K) (ι := ι) hz.1
    exact ⟨_, ⟨hu, (mcPts_smul hP c hc hz).2⟩, prMap_smul c z hc⟩
  · rintro ⟨z, ⟨hu, hz⟩, rfl⟩
    exact ⟨z, ⟨unitBlocks_subset hu, hz⟩, rfl⟩
end GlobalTheory.CompanionTheory.Ar.PB.CExt

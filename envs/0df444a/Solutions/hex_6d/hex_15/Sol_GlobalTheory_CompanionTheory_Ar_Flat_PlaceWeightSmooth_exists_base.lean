-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth.exists_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:27:28.367249+00:00
-- url     : https://prove2.me/submissions/a6be997f-c9b5-48f7-97da-457ef9121b5a

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_06.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointConjugateStatement
import Definitions.hex_2b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointExistsUniqueEmbeddingStatement
import Definitions.hex_b8.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariant
import Theorems.hex_1f.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_prMap_smul
import Theorems.hex_fa.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_prMap_contDiffOn
import Theorems.hex_f0.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_prMap_continuousAt
import Theorems.hex_8b.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_unitBlocks_subset
import Theorems.hex_2b.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_isCompact_overSet
import Theorems.hex_ff.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_prMap_mem_image
import Theorems.hex_7f.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_disjoint_image
import Theorems.hex_34.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_exists_smooth_sep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo Topology Filter Set
open scoped Manifold
open GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth
theorem _root_.solution {y : (Σ k, ι k) → Ω} {φ : F →+* Ω} (hO : OverInt y φ) (t : (F →+* ℂ) → ℝ) :
    ∃ u, IsPlaceWeight y φ t u := by
  classical
  obtain ⟨v, hv, hvt⟩ := exists_smooth_sep (fun σ : F →+* ℂ => prMap '' overSet y φ σ)
    (fun σ => ((isCompact_overSet y φ σ).image_of_continuousOn
      ((prMap_contDiffOn (K := K) (ι := ι) (n := 0)).continuousOn.mono
        fun z hz => unitBlocks_subset hz.1)).isClosed)
    (fun σ τ h => disjoint_image hO h) t
  refine ⟨fun z => v (prMap z), ⟨fun c z hc => by simp only [prMap_smul c z hc], ?_, ?_⟩⟩
  · exact hv.comp_contDiffOn prMap_contDiffOn
  · intro σ z hz
    have h1 : ∀ᶠ w in 𝓝 (prMap z), v w = t σ :=
      (hvt σ).filter_mono (nhds_le_nhdsSet (prMap_mem_image hz))
    exact Filter.Tendsto.eventually (prMap_continuousAt hz.1.1) h1
end GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth

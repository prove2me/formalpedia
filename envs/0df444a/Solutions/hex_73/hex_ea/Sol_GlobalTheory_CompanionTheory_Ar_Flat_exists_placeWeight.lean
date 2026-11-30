-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.exists_placeWeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:39:23.397812+00:00
-- url     : https://prove2.me/submissions/4cc59155-b91e-4a73-860d-765013d71b07

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_06.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointConjugateStatement
import Definitions.hex_2b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointExistsUniqueEmbeddingStatement
import Definitions.hex_b8.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariant
import Theorems.hex_6d.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_exists_base
import Theorems.hex_5a.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_cj_cj
import Theorems.hex_32.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_average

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
open PlaceWeightSmooth
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (F : Type) [Field F] [NumberField F] (y : (Σ k, ι k) → Ω) (φ : F →+* Ω) (t : (F →+* ℂ) → ℝ)
    (hO : OverInt y φ) :
    ∃ u, IsPlaceWeight y φ t u ∧ ((∀ σ, t (ComplexEmbedding.conjugate σ) = t σ) →
      ∀ z : (Σ k, ι k) → ℂ, u (fun p => (starRingEnd ℂ) (z p)) = u z) := by
  obtain ⟨u, hu⟩ := exists_base hO t
  by_cases ht : ∀ σ, t (ComplexEmbedding.conjugate σ) = t σ
  · refine ⟨_, average hu ht, fun _ z => ?_⟩
    show (u (cj z) + u (cj (cj z))) / 2 = (u z + u (cj z)) / 2
    rw [cj_cj, add_comm]
  · exact ⟨u, hu, fun h => absurd h ht⟩
end GlobalTheory.CompanionTheory.Ar.Flat

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth.disjoint_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:19:37.682719+00:00
-- url     : https://prove2.me/submissions/f4c07526-0cea-4c97-bd43-3b08e3206828

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_06.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointConjugateStatement
import Definitions.hex_2b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointExistsUniqueEmbeddingStatement
import Definitions.hex_b8.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariant
import Theorems.hex_68.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_orbit_of_prMap_eq
import Theorems.hex_8b.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_unitBlocks_subset
import Theorems.hex_3a.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_ptOver_smul
import Theorems.hex_0e.hex_84.Thm_GlobalTheory_T_complex_point_existsUnique_embedding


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
theorem _root_.solution {y : (Σ k, ι k) → Ω} {φ : F →+* Ω} (hO : OverInt y φ) {σ τ : F →+* ℂ} (hne : σ ≠ τ) :
    Disjoint (prMap '' overSet y φ σ) (prMap '' overSet y φ τ) := by
  rw [Set.disjoint_left]
  rintro w ⟨z, ⟨hzu, hzp⟩, rfl⟩ ⟨z', ⟨hzu', hzp'⟩, he⟩
  obtain ⟨c, hc, rfl⟩ := orbit_of_prMap_eq (unitBlocks_subset hzu) (unitBlocks_subset hzu') he.symm
  exact hne ((GlobalTheory.T.complex_point_existsUnique_embedding K ι Ω F y φ hO _ hzp'.1).unique (ptOver_smul hzp c hc) hzp')
end GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth

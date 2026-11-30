-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces.valAt_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:17:25.378929+00:00
-- url     : https://prove2.me/submissions/d1a4b90b-c3d5-425b-ad87-557476530793

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_ee.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsCoordsAtOfCoordTie
import Definitions.hex_b8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ZarhinBundleKernelFirstCoordEquations
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_3f.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ProjectiveLinePlaceTrivialOnConstants
import Theorems.hex_31.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_ProjCoord_genMap_push


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
namespace GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces
theorem _root_.solution {Y : Scheme.{0}} {η : Spec (CommRingCat.of Ω) ⟶ Y} {z : Spec (CommRingCat.of R) ⟶ Y}
    (f : Y ⟶ X) [IsOpenImmersion f] {a : Ω} {r : R} (h : ValAt η z a r) : ValAt (η ≫ f) (z ≫ f) a r := by
  obtain ⟨hz, s, rfl, rfl⟩ := h
  have hb : Function.Bijective (f.stalkMap (centre z)).hom := ConcreteCategory.bijective_of_isIso _
  obtain ⟨t, rfl⟩ := hb.2 s
  refine ⟨(ProjCoord.push η f ⟨centre z, hz⟩).2, t, ?_, ?_⟩
  · exact DFunLike.congr_fun (ProjCoord.genMap_push η f ⟨centre z, hz⟩) t
  · exact congrArg (fun g => g.hom t) (Scheme.stalkClosedPointTo_comp z f)
end GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces

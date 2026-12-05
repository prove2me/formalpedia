-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Close.isProper_of_support_subset
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:03:31.959835+00:00
-- url     : https://prove2.me/submissions/edf6c63d-1a91-4d5a-8e64-57dc6dfcab76

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_85.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedImmersionPullbackKernelSup
import Definitions.hex_96.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullbackOfKernelSup
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_73.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeClosedOfStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE MonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening GlobalTheory.QCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Close
variable {X : Scheme.{0}}
theorem solution {S : Scheme.{0}} (f : X ⟶ S) [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] (J T : X.IdealSheafData)
    (hT : IsProper (T.subschemeι ≫ f)) (h : (J.support : Set X) ⊆ T.support) :
    IsProper (J.subschemeι ≫ f) := by
  let K : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal J.support
  have hJK : J ≤ K := (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal).1 le_rfl
  have hTK : T ≤ K := (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal).1 h
  have hKs : (K.support : Set X) = J.support := by
    simp [K]
  let p : K.subscheme ⟶ J.subscheme := IsClosedImmersion.lift J.subschemeι K.subschemeι
    (by simpa using hJK)
  let q : K.subscheme ⟶ T.subscheme := IsClosedImmersion.lift T.subschemeι K.subschemeι
    (by simpa using hTK)
  have hp : p ≫ J.subschemeι = K.subschemeι := IsClosedImmersion.lift_fac _ _ _
  have hq : q ≫ T.subschemeι = K.subschemeι := IsClosedImmersion.lift_fac _ _ _
  have hqc : IsClosedImmersion q := by
    have : IsClosedImmersion (q ≫ T.subschemeι) := by rw [hq]; infer_instance
    exact IsClosedImmersion.of_comp q T.subschemeι
  have hsurj : Surjective p := by
    refine ⟨fun z => ?_⟩
    have h1 : J.subschemeι z ∈ (K.support : Set X) := by
      rw [hKs]; exact J.range_subschemeι.le ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := K.range_subschemeι.ge h1
    refine ⟨w, J.subschemeι.isEmbedding.injective ?_⟩
    rw [← hw, ← hp]
    rfl
  have huc : UniversallyClosed (p ≫ J.subschemeι ≫ f) := by
    rw [← Category.assoc, hp, ← hq, Category.assoc]
    infer_instance
  have : UniversallyClosed (J.subschemeι ≫ f) := .of_comp_surjective p _
  exact ⟨⟩

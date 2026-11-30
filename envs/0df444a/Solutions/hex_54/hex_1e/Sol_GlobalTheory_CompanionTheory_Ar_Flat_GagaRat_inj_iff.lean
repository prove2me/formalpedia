-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GagaRat.inj_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:45:09.391556+00:00
-- url     : https://prove2.me/submissions/effe1706-6306-4e9b-b156-df843b85dafc

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_75.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GagaLineGeneratorComplexStatement
import Definitions.hex_52.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperModelGenericFibreCompareStatement
import Definitions.hex_f9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeBasisPullbackDominantStatement
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
import Definitions.hex_db.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GagaLineGeneratorEmbedding
import Theorems.hex_7c.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_CptModel_exists_frac
import Theorems.hex_01.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_CptModel_genMap_toStalk
import Theorems.hex_55.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_CptModel_isUnit_toStalk
import Theorems.hex_fa.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_exists_frac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GagaRat
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
variable {R F : Type} [CommRing R] [Field F]
namespace GlobalTheory.CompanionTheory.Ar.Flat.GagaRat
theorem _root_.solution (e : R →+* F) (p : Cpt (CptModel.pt e)) :
    Function.Injective (genMap (CptModel.pt e) p) ↔ ∀ b, e b = 0 → ∃ u, u ∉ p.1.asIdeal ∧ u * b = 0 := by
  constructor
  · intro hi b hb
    have h0 : CptModel.tS p.1 b = 0 := hi (by rw [CptModel.genMap_toStalk, hb, map_zero])
    have key : ∀ (q : PrimeSpectrum R) (b : R), algebraMap R ((Spec.structureSheaf R).presheaf.stalk q) b = 0 →
        ∃ u, u ∉ q.asIdeal ∧ u * b = 0 := fun q b h => by
      obtain ⟨⟨u, hu⟩, h'⟩ := (IsLocalization.map_eq_zero_iff q.asIdeal.primeCompl _ b).1 h
      exact ⟨u, hu, h'⟩
    exact key p.1 b h0
  · intro H
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨a, s, hs, h⟩ := CptModel.exists_frac e p x
    have h1 : e a = 0 := by
      rw [← CptModel.genMap_toStalk e p, ← h, map_mul, hx, zero_mul]
    obtain ⟨u, hu, hua⟩ := H a h1
    have h2 : CptModel.tS p.1 a = 0 := by
      have : CptModel.tS p.1 u * CptModel.tS p.1 a = 0 := by rw [← map_mul, hua, map_zero]
      exact (CptModel.isUnit_toStalk p.1 hu).mul_right_eq_zero.1 this
    rw [h2] at h
    exact (CptModel.isUnit_toStalk p.1 hs).mul_left_eq_zero.1 h
end GlobalTheory.CompanionTheory.Ar.Flat.GagaRat

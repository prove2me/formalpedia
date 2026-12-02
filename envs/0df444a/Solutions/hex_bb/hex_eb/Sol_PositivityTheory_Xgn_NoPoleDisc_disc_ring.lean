-- Prove2me | solution 1 for PositivityTheory.Xgn.NoPoleDisc.disc_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:11:33.733921+00:00
-- url     : https://prove2.me/submissions/57345839-8019-4644-a407-f7f679e8fa58

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c6.hex_54.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsHolomorphicChartAtPoint
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_d9.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValueLocallyRegularFunction
import Definitions.hex_63.hex_22.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisAlt
import Definitions.hex_bd.hex_08.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsHolomorphicDiscAvoidingPole
import Theorems.hex_26.hex_c1.Thm_PositivityTheory_Xgn_NoPoleDisc_disc_domain
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.NoPoleDisc
open PositivityTheory.Xgn.HolomorphicChart
namespace PositivityTheory.Xgn.NoPoleDisc
theorem _root_.solution {K A S : Type} [Field K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing S] [IsDomain S] [IsRegularLocalRing S] [Algebra A S] (p : Ideal A) [p.IsPrime] [IsLocalization.AtPrime S p]
    (σ : K →+* ℂ) {c a b : A} (hc : algebraMap A S c ≠ 0) (ha : a ∈ p) (hb : b ∉ p) :
    ∃ (ψ : (Fin 1 → ℂ) → (A →+* ℂ)) (C : ℝ), IsHolPts (ball 0 1) ψ ∧
      (∀ z ∈ ball (0 : Fin 1 → ℂ) 1, (ψ z).comp (algebraMap K A) = σ) ∧ (∀ z t, algebraMap A S t = 0 → ψ z t = 0) ∧
      ∀ z ∈ punct 1 1 1, ψ z c ≠ 0 ∧ ψ z b ≠ 0 ∧ ‖ψ z a / ψ z b‖ ≤ C * ‖z 0‖ := by
  let I := RingHom.ker (algebraMap A S)
  have : I.IsPrime := RingHom.ker_isPrime _
  let : Algebra (A ⧸ I) S := (RingHom.kerLift (algebraMap A S)).toAlgebra
  have hm : ∀ x : A, algebraMap (A ⧸ I) S (Ideal.Quotient.mk I x) = algebraMap A S x := fun _ => rfl
  let p' : Ideal (A ⧸ I) := (IsLocalRing.maximalIdeal S).comap (algebraMap (A ⧸ I) S)
  have hp : ∀ x : A, Ideal.Quotient.mk I x ∈ p' ↔ x ∈ p := fun x =>
    IsLocalization.AtPrime.to_map_mem_maximal_iff S p x
  have : IsLocalization.AtPrime S p' := by
    refine (isLocalization_iff _ _).2 ⟨fun y => ?_, fun s => ?_, fun h => ⟨1, ?_⟩⟩
    · exact (IsLocalRing.notMem_maximalIdeal).1 y.2
    · obtain ⟨⟨x, y⟩, h⟩ := IsLocalization.surj p.primeCompl s
      exact ⟨⟨Ideal.Quotient.mk I x, Ideal.Quotient.mk I y, fun h' => y.2 ((hp y).1 h')⟩, h⟩
    · rw [RingHom.kerLift_injective _ h]
  obtain ⟨ψ, C, b₁, b₂, b₃⟩ := disc_domain (S := S) p' σ (c := Ideal.Quotient.mk I c) (a := Ideal.Quotient.mk I a)
    (b := Ideal.Quotient.mk I b) (fun h => hc (by rw [← hm, h, map_zero])) ((hp a).2 ha) (fun h => hb ((hp b).1 h))
  refine ⟨fun z => (ψ z).comp (Ideal.Quotient.mk I), C, ⟨isOpen_ball, fun x => b₁.2 _⟩, fun z hz => b₂ z hz,
    fun z t ht => ?_, b₃⟩
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 ht, map_zero]
end PositivityTheory.Xgn.NoPoleDisc

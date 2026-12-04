-- Prove2me | solution 1 for AnalyticReference.An.exists_cptOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:08:51.794236+00:00
-- url     : https://prove2.me/submissions/bc0c285f-7c7d-4d6f-8aa1-e9c77f620f3e

import Definitions.hex_9f.hex_a2.Def_Development_WeilBound_CoreStatements_CentralCharts_AnalyticAtEval
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_9a.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NonemptyCptOverOfFlatPreimmersion
import Definitions.hex_4f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentOpenStalksDomain
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_ed.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundleStatement
import Definitions.hex_aa.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFlagDegreeStatement
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeVectorBundleStatement
import Definitions.hex_8b.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameDomainInSegreChartStatement
import Definitions.hex_2b.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentMatchesModelComponentStatement
import Definitions.hex_1f.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeLatticeComparisonStatement
import Definitions.hex_59.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagCmTypeLatticeComparisonStatement
import Definitions.hex_59.hex_71.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExteriorCoeffBaseChangeCompatStatement
import Definitions.hex_8a.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeExteriorLatticeComparisonStatement
import Definitions.hex_99.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagWeightedDegreeSectionStatement
import Definitions.hex_7a.hex_f3.Def_Development_WeilBound_CoreStatements_CentralCharts_IsCoeffAtOfSmul
import Theorems.hex_e6.hex_ad.Thm_AnalyticReference_An_int_frac
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_12.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_cpt_open_integral
import Theorems.hex_2d.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_genPt_specializes_of_specializes
import Theorems.hex_2b.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_Flat_nonempty_cptOver_of_fraction
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ad.hex_b0.Thm_GlobalTheory_SchemeWords_isProper_of_isProjOver
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open Filter Topology GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} [NumberField c.F] {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω : Type}
  [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
namespace AnalyticReference.An
theorem _root_.solution (𝔐 : HodgeCpt Y S y) :
    ∃ (U : Set (Xo.XF c)) (Z : CptOver Y U), genPt 𝔐.ξ₀ = genPt (Z.ξ₀ ≫ Y.j) := by
  have hβ := int_frac c.F
  haveI : IsProper Y.s := GlobalTheory.SchemeWords.isProper_of_isProjOver Y.proj
  haveI : IsLocallyNoetherian Y.X := LocallyOfFiniteType.isLocallyNoetherian Y.s
  obtain ⟨W, hW, -, -⟩ := cpt_open_integral Y.X 𝔐.Ω₀ 𝔐.ξ₀ 𝔐.gen₀
  have hsq : (𝔐.ξ ≫ 𝔐.f) ≫ Y.s = spMap 𝔐.cst ≫ spMap (algebraMap (𝓞 c.F) c.F) := by
    rw [Category.assoc, 𝔐.cst_over]
    unfold spMap
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let w := pullback.lift (𝔐.ξ ≫ 𝔐.f) (spMap 𝔐.cst) hsq
  have hw1 : w ≫ pullback.fst _ _ = 𝔐.ξ ≫ 𝔐.f := pullback.lift_fst _ _ _
  have hgen : genPt (𝔐.ξ ≫ 𝔐.f) = genPt 𝔐.ξ₀ := by
    rw [show 𝔐.ξ ≫ 𝔐.f = _ from 𝔐.fn_over]
    exact congrArg (fun x => 𝔐.ξ₀ x) (Subsingleton.elim (α := PrimeSpectrum 𝔐.Ω₀) _ _)
  have hne : ((pullback.fst Y.s (spMap (algebraMap (𝓞 c.F) c.F)) ⁻¹ᵁ W : Scheme.Opens _) :
      Set ↥(pullback Y.s (spMap (algebraMap (𝓞 c.F) c.F)))).Nonempty := by
    refine ⟨genPt w, ?_⟩
    have e : genPt (w ≫ pullback.fst _ _) ∈ W := by
      rw [hw1, hgen]
      exact (hW _).2 specializes_rfl
    exact e
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := Y.jQ_dense.exists_mem_open (TopologicalSpace.Opens.isOpen _) hne
  have hu' : genPt 𝔐.ξ₀ ⤳ Y.j u := (hW _).1 hu
  obtain ⟨Z⟩ := nonempty_cptOver_of_fraction hβ.1 hβ.2.2 Y (irreducibleComponent u)
    (irreducibleComponent_mem_irreducibleComponents u)
  have hz : genPt (Z.ξ₀ ≫ Y.j) ⤳ Y.j u := ((Z.closure u).1 mem_irreducibleComponent).map Y.j.continuous
  exact ⟨_, Z, ((genPt_specializes_of_specializes _ 𝔐.gen₀ hu' hz).antisymm
      (genPt_specializes_of_specializes _ Z.gen hz hu')).eq⟩
end AnalyticReference.An

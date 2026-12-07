-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MixZ.ArchEq.Crit.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:48:40.409739+00:00
-- url     : https://prove2.me/submissions/101527d0-2b2a-4b4d-917e-b4aa4a97d80b

import Mathlib
import Definitions.hex_53.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatiosEqOfSameOrbit
import Definitions.hex_8b.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCyclePointDictionaryStatement
import Definitions.hex_10.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComplexPointLiftsToMulticoneStatement
import Definitions.hex_25.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointsEqIffSameTorusOrbitStatement
import Definitions.hex_4a.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnderOfSameOrbitStatement
import Definitions.hex_f0.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DehomogenizedEvalEqRatioStatement
import Definitions.hex_77.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsSheetOnlyNull
import Definitions.hex_33.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCriticalFibreInfinite
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_b1.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BadProjectionLocusNull
import Theorems.hex_cc.hex_3a.Thm_GlobalTheory_CompanionTheory_MixZ_ArchEq_Crit_ev_coord
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_ad.hex_df.Thm_GlobalTheory_T_complex_point_lifts_to_multicone
import Theorems.hex_99.hex_61.Thm_GlobalTheory_T_isUnder_of_same_orbit
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_61.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_fibreFinite
import Theorems.hex_21.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mem_mcPts_of_sameOrbit
import Theorems.hex_08.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_sameOrbit_of_segre


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.Points GlobalTheory.ChartGlue
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MixZ
open ReciprocityTheory.ChartRestriction.G.Geo (mcPts IsMultiHomog SameOrbit segre fibre IsGoodProj IsSheet HermLine IsSmoothHerm sheetDensity maDensity ptsIntegral ptsIntegralAt pot)
open ReciprocityTheory.ChartRestriction.G.AI.I2 (IsRatSectionOn logNormRat)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.ArchEq GlobalTheory.CompanionTheory.MixZ.ArchEq.Crit
open Filter Topology
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.PtsSheetOnlyNull
open ReciprocityTheory.ChartRestriction.G.Geo (MRing fibreFinite sameOrbit_of_segre mem_mcPts_of_sameOrbit)
variable {m : ℕ} {n : Fin (m + 1) → ℕ} {X : Scheme.{0}} {i : X ⟶ MP ℤ m n} {D : ℕ}
variable [IsIntegral X] [IsClosedImmersion i]
namespace GlobalTheory.CompanionTheory.MixZ.ArchEq.Crit
theorem _root_.solution (hPh : ReciprocityTheory.ChartRestriction.G.Geo.IsMultiHomogIdeal (ptIdeal (i (genericPoint X))))
    (c : GlobalTheory.AlgChart (i ≫ mpStr ℤ m n) σ₀ D) {y : GlobalTheory.CxPts (i ≫ mpStr ℤ m n) σ₀} :
    ∃ (O : Set (Fin D → ℂ)) (γ : (Fin D → ℂ) → (Σ k, Bk n k) → ℂ), IsOpen O ∧
      (y ∈ c.e.source → c.finChart y ∈ O) ∧ O ⊆ c.finChart.target ∧ DifferentiableOn ℂ γ O ∧
      ∀ v ∈ O, Over i (c.finChart.symm v) (γ v) ∧ γ v ∈ mcPts (ptIdeal (i (genericPoint X))) := by
  obtain ⟨z, hzP, hz⟩ := GlobalTheory.T.complex_point_lifts_to_multicone m n X i y
  choose p hp using hzP.1
  have hyW : y ∈ ptsIn (i ≫ mpStr ℤ m n) σ₀ (i ⁻¹ᵁ mchart p) :=
    CxPts.mem_ptsIn.2 (Set.mem_iInter.2 fun k => CxPts.mem_ptsIn.1 ((hz k (p k)).1.2 (hp k)))
  set W := i ⁻¹ᵁ mchart p with hW
  refine ⟨c.finChart.target ∩ c.finChart.symm ⁻¹' ptsIn (i ≫ mpStr ℤ m n) σ₀ W,
    fun v q => ev (i ≫ mpStr ℤ m n) σ₀ W (i.app _ (dehomog p (MvPolynomial.X q))) (c.finChart.symm v),
    c.finChart.isOpen_inter_preimage_symm (isOpen_ptsIn W), fun hys => ?_, Set.inter_subset_left, ?_, ?_⟩
  · refine ⟨c.finChart.map_source hys, ?_⟩
    rw [Set.mem_preimage, c.finChart.left_inv hys]
    exact hyW
  · refine differentiableOn_pi.2 fun q => ?_
    exact ((c.analyticOnNhd_finChart_iff (isOpen_ptsIn W) _).2 (c.holo W _)).differentiableOn
  · rintro v ⟨-, hvW⟩
    obtain ⟨z', hz'P, hz'⟩ := GlobalTheory.T.complex_point_lifts_to_multicone m n X i (c.finChart.symm v)
    have hne : ∀ k, z' ⟨k, p k⟩ ≠ 0 := fun k => (hz' k (p k)).1.1 (by
      refine CxPts.mem_ptsIn.2 ?_
      exact Set.mem_iInter.1 (CxPts.mem_ptsIn.1 hvW) k)
    have hso : SameOrbit (fun q => ev (i ≫ mpStr ℤ m n) σ₀ W (i.app _ (dehomog p (MvPolynomial.X q)))
        (c.finChart.symm v)) z' := by
      refine ⟨fun k => (z' ⟨k, p k⟩)⁻¹, fun k => inv_ne_zero (hne k), ?_⟩
      funext q
      rw [ev_coord p hvW hz' q, div_eq_inv_mul]
    exact ⟨GlobalTheory.T.isUnder_of_same_orbit m n _ _ _ hz' hso, mem_mcPts_of_sameOrbit hPh hso hz'P⟩
end GlobalTheory.CompanionTheory.MixZ.ArchEq.Crit

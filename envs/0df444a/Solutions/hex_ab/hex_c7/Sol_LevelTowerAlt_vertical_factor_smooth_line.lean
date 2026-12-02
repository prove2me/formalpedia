-- Prove2me | solution 1 for LevelTowerAlt.vertical_factor_smooth_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:26:44.194225+00:00
-- url     : https://prove2.me/submissions/1d1e3cdb-bcf2-4963-86f9-64a0dab230d0

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_89.hex_a2.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContDiffAtSmoothOnProj
import Definitions.hex_7c.hex_92.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_VerticalFactorSmoothLine
import Theorems.hex_f4.hex_81.Thm_LevelTowerAlt_eval_conjVec
import Theorems.hex_5a.hex_5e.Thm_LevelTowerAlt_symmLine_smooth
import Theorems.hex_49.hex_3c.Thm_LevelTowerAlt_symmLine_conj
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_c7.hex_74.Thm_LevelTowerAlt_exists_log_re
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_82.hex_08.Thm_P2M_GroundTheory_Heights__Heights_CoordConeArithVar_proof_c88814975c4f
import Theorems.hex_8e.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_proof_0b345c655c4f
import Theorems.hex_9b.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G1_proof_dd5ab1a38891
import Theorems.hex_ed.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_proof_6391c2b346d6
import Theorems.hex_31.hex_93.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_AnalyticImplicitChart_proof_243fc403b1d4
import Theorems.hex_7e.hex_92.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_CriticalFlatNotInjective_proof_f80efec1da54
import Theorems.hex_4d.hex_81.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_GermFiniteProjection_proof_717bd219ddcc
import Theorems.hex_da.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_HolomorphicKernelFibre_proof_df2bd597bf1a
import Theorems.hex_f7.hex_64.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_InjectiveHolomorphicInverse_proof_0b742c511c74
import Theorems.hex_0a.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_InjectiveHolomorphicJacobianNeZero_proof_bcf6e9d8a02c
import Theorems.hex_5e.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_RegularLocusDense_proof_ee86a3a1f765
import Theorems.hex_ff.hex_39.Thm_P2M_GroundTheory_Heights__Heights_InjectiveHolomorphicDerivNeZero_proof_0e516cf86a2c
import Theorems.hex_61.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_proof_5fd7126bc8a9
import Theorems.hex_6f.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFHoriz_proof_6881e5826e1b
import Theorems.hex_b9.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsPotLaplacian_proof_8f110261dda5
import Theorems.hex_03.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermExtend_proof_2515a286e059
import Theorems.hex_83.hex_78.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HoloInjDerivInj_proof_d7bf23f101fa
import Theorems.hex_46.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_InvDerivDecay_proof_df326dbb8b19
import Theorems.hex_c2.hex_98.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianDecayZero_proof_0954bde49798
import Theorems.hex_28.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianLogGrowth_proof_9994d7304fbb
import Theorems.hex_23.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ProjLineAmple_proof_144eb0aa8e30
import Theorems.hex_61.hex_05.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_proof_98f7e1cbdfbe
import Theorems.hex_3d.hex_21.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_exists_forms_90cc97ab6571
import Theorems.hex_a4.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_proof_c2870cc35169
import Theorems.hex_62.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_vertFactor_eq_40cfd8ddd9b5
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81
import Theorems.hex_e6.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Regular_RiemannExtensionSlices_proof_5560ddb795d4
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt
namespace LevelTowerAlt
theorem _root_.solution : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : Ψ → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (D : ComponentData II Ψ K J Ω W), ∀ p ∈ D.S, (∃ A : HermLine J, A.a = D.vdeg p ∧ IsSmoothHerm A ∧ IsConjInvariantH A ∧ ∀ z ∈ mcPts (mCoordIdeal D.y), A.h z = D.vertFactor p z) ∧ ∀ a, ∀ t ∈ Metric.ball (0 : Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ) 1, ∃ G : (Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ) → ℂ, AnalyticAt ℂ G t ∧ ∀ᶠ t' in 𝓝 t, Real.log (D.vertFactor p ((D.chart a).γ t')) = (G t').re := by
  intro K _ J _ II Ψ _ Ω _ _ W _ _ D p hp
  have hpos := VertFactorPos.proof II Ψ K J Ω W D p hp
  have hsm := VertFactorSmooth.proof VertFactorPos.proof II Ψ K J Ω W D p hp
  constructor
  · obtain ⟨Z, hZa, hZs, hZ⟩ := HermExtend.proof K J (mCoordIdeal D.y) (D.vdeg p) (D.vertFactor p) D.arith.2.1.2.1
      hpos hsm.1 hsm.2
    refine ⟨symmLine Z, hZa, symmLine_smooth hZs, symmLine_conj Z, fun z hz => ?_⟩
    have hconj : D.vertFactor p (conjVec z) = D.vertFactor p z := by
      obtain ⟨dG, dH, G, H, hG, hH, hdeg, hrel, hHz⟩ := VertFactorSmooth.exists_forms D hp hz
      rw [VertFactorSmooth.vertFactor_eq D hp (SncPiece.conj_mem hz) hG hH hdeg hrel
          (by rw [eval_conjVec]; exact (map_ne_zero _).2 hHz),
        VertFactorSmooth.vertFactor_eq D hp hz hG hH hdeg hrel hHz, eval_conjVec, eval_conjVec, ← map_div₀,
        Complex.norm_conj]
    show Real.sqrt (Z.h z * Z.h (conjVec z)) = _
    rw [hZ z hz, hZ _ (SncPiece.conj_mem hz), hconj, Real.sqrt_mul_self (hpos z hz).le]
  · intro a t ht
    have hz := (D.chart a).mem t ht
    obtain ⟨dG, dH, G, H, hG, hH, hdeg, hrel, hHz⟩ := VertFactorSmooth.exists_forms D hp hz
    have hγ := (D.chart a).analytic t ht
    have hev : ∀ f : MRing J, AnalyticAt ℂ
        (fun t' => MvPolynomial.eval ((D.chart a).γ t') (MvPolynomial.map (Int.castRingHom ℂ) f)) t := fun f =>
      AnalyticAt.comp (g := fun z => MvPolynomial.eval z (MvPolynomial.map (Int.castRingHom ℂ) f))
        (AnalyticOnNhd.eval_mvPolynomial _ _ (Set.mem_univ _)) hγ
    have h0 := hpos _ hz
    rw [VertFactorSmooth.vertFactor_eq D hp hz hG hH hdeg hrel hHz] at h0
    obtain ⟨L, hL, hLe⟩ := exists_log_re ((hev G).div (hev H) hHz) (norm_pos_iff.1 h0)
    refine ⟨L, hL, ?_⟩
    filter_upwards [hLe, (hev H).continuousAt.eventually_ne hHz, Metric.isOpen_ball.mem_nhds ht] with t' h1 h2 h3
    rw [VertFactorSmooth.vertFactor_eq D hp ((D.chart a).mem t' h3) hG hH hdeg hrel h2]
    exact h1
end LevelTowerAlt

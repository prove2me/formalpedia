-- Prove2me | solution 1 for LevelTowerAlt.MuBd.local_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:42:13.932761+00:00
-- url     : https://prove2.me/submissions/dafd199d-a411-413f-9f50-4997442dd768

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_d9.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_GramAtLocalLog
import Definitions.hex_96.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ContDiffAtSqrtQuotNormSq
import Definitions.hex_20.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeMetricFramePropertiesStatement
import Definitions.hex_f3.hex_ff.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SubmatrixGram
import Definitions.hex_d4.hex_28.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_MuPotentialSmoothOffBoundary
import Theorems.hex_fe.hex_01.Thm_LevelTowerAlt_MuBd_frame_local
import Theorems.hex_8f.hex_f8.Thm_LevelTowerAlt_MuBd_log_sqrt_quot
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_e0.hex_cd.Thm_GlobalTheory_CompanionTheory_Relay_hodge_metric_frame_properties
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_d9.hex_2f.Thm_GlobalTheory_T_hodge_metric_frame_properties
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_f2.hex_32.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_IsValueAt_mul_6188985f426a
import Theorems.hex_ef.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_RegularAt_mul_acfc3014ac29
import Theorems.hex_cb.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_WedgeTransition_proof_0877a58c8fcd
import Theorems.hex_6f.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFHoriz_proof_6881e5826e1b
import Theorems.hex_b9.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsPotLaplacian_proof_8f110261dda5
import Theorems.hex_17.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_GramAtPosDef_proof_bee482b7bbb2
import Theorems.hex_44.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_eventually_inFrameDomain_80d5c9e6a442
import Theorems.hex_46.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_InvDerivDecay_proof_df326dbb8b19
import Theorems.hex_c2.hex_98.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianDecayZero_proof_0954bde49798
import Theorems.hex_28.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianLogGrowth_proof_9994d7304fbb
import Theorems.hex_6f.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuWeightChartSmooth_contDiffAt_valAt_d0d28adbae99
import Theorems.hex_8e.hex_75.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuWeightChartSmooth_contDiffAt_zpow_of_ne_928e8547a67b
import Theorems.hex_23.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ProjLineAmple_proof_144eb0aa8e30
import Theorems.hex_50.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_GramDetSandwich_proof_fe99148fe4ce
import Theorems.hex_e6.hex_87.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MuFrameExists_proof_2978fc153088
import Theorems.hex_94.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MuFrameNormLocal_regularAt_of_isUnitOn_c8ee8e34b3bf
import Theorems.hex_a6.hex_14.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MuFrameNormLocal_valAt_eq_complexPoint_reading_e94999fa6cb3
import Theorems.hex_56.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MuLineNormEq_proof_e3c6c5fc6daf
import Theorems.hex_76.hex_49.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ULogBound_proof_de64449d1f00
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt LevelTowerAlt.MuBd
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements Asymptotics
open scoped ComplexOrder
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  (D : ComponentData II Ψ K J Ω W)
namespace LevelTowerAlt.MuBd
theorem _root_.solution (Hd : HodgeData D) (a : Fin D.nCharts) {t₀ : (Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ)} (hball : t₀ ∈ Metric.ball 0 1)
    (l : ∀ τ, Fin (D.h τ).m)
    (hdl : ∀ τ, InFrameDomain D.y ((D.h τ).chart (l τ)) ((D.h τ).fr (l τ)) ((D.chart a).γ t₀)) :
    ∃ (A : (Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ) → ℝ) (S : Ψ → (Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ) → Matrix (Fin D.N) (Fin D.N) ℂ),
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A t₀ ∧
      (∀ τ p q, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => S τ t p q) t₀) ∧
      (∀ τ, Function.Injective (S τ t₀).mulVec) ∧
      ∀ᶠ t in 𝓝 t₀, (D.chart a).γ t ∈ D.Xo →
        (∀ τ, ((S τ t)ᴴ * (D.h τ).gram (l τ) ((D.chart a).γ t) * S τ t).PosDef) ∧
        phMu Hd ((D.chart a).γ t) = A t + ∑ τ,
          (Real.log ((S τ t)ᴴ * (D.h τ).gram (l τ) ((D.chart a).γ t) * S τ t).det.re -
            Real.log (((S τ t)ᴴ * (D.h τ).gram (l τ) ((D.chart a).γ t) * S τ t).submatrix
              (headIdx D.j_le_N) (headIdx D.j_le_N)).det.re) / 2 := by
  obtain ⟨hex, heq, -, -⟩ := GlobalTheory.T.hodge_metric_frame_properties K J II Ψ Ω W D Hd
  have hγ : ContinuousAt (D.chart a).γ t₀ := ((D.chart a).analytic t₀ hball).continuousAt
  have hz₀ : (D.chart a).γ t₀ ∈ mcPts (mCoordIdeal D.y) := (D.chart a).mem t₀ hball
  obtain ⟨d⟩ := hex _ hz₀
  choose S hS hinj hG using fun τ => frame_local D τ a hball (d.adapted τ).1 d.inDom (l τ) (hdl τ)
  obtain ⟨hur, hu0⟩ := MuFrameNormLocal.regularAt_of_isUnitOn hz₀ d.inDom d.unit
  have hγp : ∀ p, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (D.chart a).γ t p) t₀ :=
    contDiffAt_pi.1 ((((D.chart a).analytic t₀ hball).contDiffAt).restrict_scalars ℝ)
  have hA : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => ‖IndefiniteRowSideFullHecke.LowerBoundFree.valAt D.y d.u ((D.chart a).γ t)‖ *
      ∏ k, ‖(D.chart a).γ t ⟨k, d.c k⟩‖ ^ Hd.aMu k) t₀ :=
    (ContDiffAt.norm ℝ (HermMetric.contDiffAt_valAt Metric.isOpen_ball (D.chart a).analytic
      (fun w hw => (D.chart a).mem w hw) hball hur) hu0).mul (contDiffAt_prod fun k _ =>
        MuWeightChartSmooth.contDiffAt_zpow_of_ne (ContDiffAt.norm ℝ (hγp _) (d.inDom.1 k))
          (norm_ne_zero_iff.2 (d.inDom.1 k)) _)
  have hA0 : ‖IndefiniteRowSideFullHecke.LowerBoundFree.valAt D.y d.u ((D.chart a).γ t₀)‖ *
      ∏ k, ‖(D.chart a).γ t₀ ⟨k, d.c k⟩‖ ^ Hd.aMu k ≠ 0 :=
    mul_ne_zero (norm_ne_zero_iff.2 hu0) (Finset.prod_ne_zero_iff.2 fun k _ =>
      zpow_ne_zero _ (norm_ne_zero_iff.2 (d.inDom.1 k)))
  refine ⟨_, S, hA.log hA0, hS, hinj, ?_⟩
  filter_upwards [Filter.eventually_all.2 hG, HermMetricEq.eventually_inFrameDomain hγ d.inDom,
    hA.continuousAt.eventually_ne hA0] with t h1 h2 h3 hXo
  have hP : ∀ τ, ((S τ t)ᴴ * (D.h τ).gram (l τ) ((D.chart a).γ t) * S τ t).PosDef := fun τ => by
    rw [← h1 τ hXo]
    exact GramAtPosDef.proof D τ _ d.c d.f (d.b τ) hXo (d.adapted τ).1 h2
  refine ⟨hP, ?_⟩
  have e := (heq _ hXo ⟨d.c, d.f, h2, d.b, d.adapted, d.u, d.unit, d.eq⟩).2
  unfold phMu
  rw [e]
  change Real.log (‖valAt D.y d.u ((D.chart a).γ t)‖ * (∏ k, ‖(D.chart a).γ t ⟨k, d.c k⟩‖ ^ Hd.aMu k) *
    ∏ τ, Real.sqrt (quotNormSq D.j_le_N (gramAt (D.h τ) (d.b τ) ((D.chart a).γ t)))) = _
  simp only [fun τ => h1 τ hXo]
  rw [MuFrameNormLocal.valAt_eq_complexPoint_reading hXo.1, Real.log_mul h3
    (Finset.prod_ne_zero_iff.2 fun τ _ => (log_sqrt_quot _ (hP τ)).1.ne'),
    Real.log_prod fun τ _ => (log_sqrt_quot _ (hP τ)).1.ne']
  simp only [fun τ => (log_sqrt_quot D.j_le_N (hP τ)).2]
end LevelTowerAlt.MuBd

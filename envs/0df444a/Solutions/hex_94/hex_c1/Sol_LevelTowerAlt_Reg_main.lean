-- Prove2me | solution 1 for LevelTowerAlt.Reg.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:45:07.916155+00:00
-- url     : https://prove2.me/submissions/93cca8a0-d076-476e-8918-f7e59ba9b08e

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_48.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PMaxOscillation
import Definitions.hex_4c.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PMollifierLowerBound
import Definitions.hex_0f.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PChartComparison
import Definitions.hex_d9.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPolyMaxLowerBound
import Definitions.hex_ab.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PTruncPsh
import Definitions.hex_e9.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PTruncTransfer
import Definitions.hex_e7.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PCutoffs
import Definitions.hex_16.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsSmoothConjInvariantMetricStatement
import Definitions.hex_63.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPotentialChartsWithRadiiStatement
import Definitions.hex_20.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeMetricFramePropertiesStatement
import Definitions.hex_eb.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgePotentialSmoothOffBoundaryStatement
import Definitions.hex_fb.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPotentialFromSncChartsStatement
import Definitions.hex_5c.hex_5f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExpLeLogR
import Definitions.hex_7f.hex_dc.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsTiedRegularSetting
import Theorems.hex_20.hex_31.Thm_LevelTowerAlt_Reg_logRat_proj
import Theorems.hex_55.hex_98.Thm_LevelTowerAlt_Reg_exists_bound_log
import Theorems.hex_e6.hex_c1.Thm_LevelTowerAlt_Reg_exists_radius
import Theorems.hex_32.hex_86.Thm_LevelTowerAlt_Reg_exists_tied
import Theorems.hex_a3.hex_5d.Thm_LevelTowerAlt_Reg_mem_Yo
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_96.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SncPiece_isOpen_offBd
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_7c.hex_a8.Thm_GlobalTheory_CompanionTheory_Relay_exists_potential_charts_with_radii
import Theorems.hex_8d.hex_cb.Thm_GlobalTheory_CompanionTheory_Relay_exists_potential_from_snc_charts
import Theorems.hex_4a.hex_cd.Thm_GlobalTheory_CompanionTheory_Relay_exists_smooth_conj_invariant_metric
import Theorems.hex_e0.hex_cd.Thm_GlobalTheory_CompanionTheory_Relay_hodge_metric_frame_properties
import Theorems.hex_f3.hex_f0.Thm_GlobalTheory_CompanionTheory_Relay_hodge_potential_smooth_off_boundary
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_41.hex_72.Thm_GlobalTheory_T_exists_potential_charts_with_radii
import Theorems.hex_bb.hex_0c.Thm_GlobalTheory_T_exists_potential_from_snc_charts
import Theorems.hex_ab.hex_b8.Thm_GlobalTheory_T_exists_smooth_conj_invariant_metric
import Theorems.hex_d9.hex_2f.Thm_GlobalTheory_T_hodge_metric_frame_properties
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_T_hodge_potential_smooth_off_boundary
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_0c.hex_61.Thm_LevelTowerAlt_Reg_isPsh_star
import Theorems.hex_16.hex_0a.Thm_LevelTowerAlt_Reg_piece
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_65.hex_17.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_IsValueAt_add_7960d46b8ce3
import Theorems.hex_62.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_RegularAt_add_a272ea415c83
import Theorems.hex_81.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Regular_PotentialCharts_mid_subset_source_96b409876f03
import Theorems.hex_38.hex_2d.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_coordDiv_closed
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open LevelTowerAlt LevelTowerAlt.Reg
open Filter Topology Metric
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Cusp
open GroundTheory.Heights₂.Heights.Regular
open ReciprocityTheory.AnForm.A (IsPsh coordDiv)
open scoped ContDiff
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {D : ComponentData II Ψ K J Ω W}
namespace LevelTowerAlt.Reg
theorem _root_.solution (Hd : HodgeData D) (M : XModel D) (hP : ChartPsh D (phMu Hd)) :
    ∃ S : LogLogRegularisationSetting M D.Xo (muLine Hd), S.IsTied := by
  classical
  obtain ⟨ref, hra, hrs, hrc⟩ := GlobalTheory.T.exists_smooth_conj_invariant_metric K J Hd.aMu
  obtain ⟨hsm, hbd⟩ := GlobalTheory.T.hodge_potential_smooth_off_boundary K J II Ψ Ω W D Hd
  obtain ⟨-, -, -, hO⟩ := GlobalTheory.T.hodge_metric_frame_properties K J II Ψ Ω W D Hd
  have hrad : ∀ (a : Fin D.nCharts) (t₀ : Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ), ∃ r > (0 : ℝ), (∀ i, t₀ i ≠ 0 → r ≤ ‖t₀ i‖) ∧
      (‖t₀‖ ≤ 1 / 2 → ∃ C > (0 : ℝ), ∀ t ∈ offBd D a, ‖t - t₀‖ < r →
        -(C * Real.log ((D.chart a).logR t)) ≤ phMu Hd ((D.chart a).γ t) ∧ phMu Hd ((D.chart a).γ t) ≤ C ∧
          ‖fderiv ℝ (fun s => phMu Hd ((D.chart a).γ s)) t‖ ≤
            C * (D.chart a).logR t ^ C * Real.exp ((D.chart a).logR t / 2)) := by
    intro a t₀
    by_cases h : ‖t₀‖ ≤ 1 / 2
    · obtain ⟨e, he, C, hC, hb⟩ := hbd a t₀ h
      obtain ⟨r, hr, hre, hri⟩ := exists_radius t₀ he
      exact ⟨r, hr, hri, fun _ => ⟨C, hC, fun t ht h' => hb t ht (h'.trans_le hre)⟩⟩
    · obtain ⟨r, hr, -, hri⟩ := exists_radius t₀ one_pos
      exact ⟨r, hr, hri, fun h' => absurd h' h⟩
  choose r hr hri hrb using hrad
  obtain ⟨P, S, -, hth, had, hsnc, -, hpc⟩ := GlobalTheory.T.exists_potential_charts_with_radii K J II Ψ Ω W D M ref r hrs hrc hr
  obtain ⟨rf, f, Bf, hr1, hf, hrf⟩ := GlobalTheory.T.exists_potential_from_snc_charts K J II Ψ Ω W D M P S had hsnc
  let ph : M.Xc → ℝ := logRat M (muLine Hd) ref
  have hph : ∀ z ∈ mcPts (mCoordIdeal D.y), ph (M.proj z) = phMu Hd z - Real.log (ref.h z) :=
    fun z hz => logRat_proj M hra hz
  have hT : ∀ j, (P.chart j).target = ball 0 1 := fun j => (hsnc j).1
  have key : ∀ j, ContDiffOn ℝ ∞ (fun y => P.q j y + ph ((P.chart j).symm y)) (ball 0 1 \ coordDiv (S j)) ∧
      IsPsh (ball 0 1 \ coordDiv (S j)) (fun y => P.q j y + ph ((P.chart j).symm y)) ∧
      ∃ C' c : ℝ, 0 < C' ∧ ∀ t ∈ ball (0 : Fin D.n → ℂ) 1 \ coordDiv (S j), ∀ ρ : ℝ,
        Real.exp 1 + c + ∑ i ∈ S j, Real.log (‖t i‖ ^ 2)⁻¹ ≤ ρ →
          ph ((P.chart j).symm t) ≤ C' ∧ -C' * Real.log ρ ≤ ph ((P.chart j).symm t) ∧
            ‖fderiv ℝ (fun y => P.q j y + ph ((P.chart j).symm y)) t‖ ≤ C' * ρ ^ C' * Real.exp (ρ / 2) := by
    intro j
    obtain ⟨a, t₀, ε, h₀, hε, hεr, hε', hγ⟩ := hpc j
    have hsep : ∀ i, t₀ i ≠ 0 → 2 * ε ≤ ‖t₀ i‖ := fun i hi => hεr.trans (hri a t₀ i hi)
    have hS := had.mem_iff_of_piece (hT j) h₀ hε hε' (fun i _ => hsep i)
      (hγ.imp (fun h t ht => (h t ht).1) fun h t ht => (h t ht).1)
    obtain ⟨C, hC, hb⟩ := hrb a t₀ h₀
    obtain ⟨Q, hQ⟩ := exists_bound_log (n := D.n) (D.chart a) hrs
    have hn : ∀ t : Fin D.n → ℂ, ‖t‖ < 1 → ‖t₀ + (ε : ℂ) • t‖ ≤ 3 / 4 := fun t ht => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      nlinarith [norm_nonneg t]
    have hm : ∀ t : Fin D.n → ℂ, ‖t‖ < 1 → (D.chart a).γ (t₀ + (ε : ℂ) • t) ∈ mcPts (mCoordIdeal D.y) :=
      fun t ht => (D.chart a).mem _ (SncPiece.add_smul_mem_ball h₀ hε hε' (ht.trans one_lt_two))
    rw [hT j] at hγ
    rcases hγ with hγ | hγ
    · refine piece (n := D.n) (D.chart a) (SncPiece.isOpen_offBd D a) (hsm a) (hP a) h₀ hε hε' hsep hC
        (fun t ht h' => hb t ht (h'.trans_le hεr)) (ContinuousLinearMap.id ℝ _) (fun _ _ => rfl)
        (fun _ _ h => h) hS (Q := Q) (fun t ht => ?_) (fun t ht _ => ?_)
      · rw [(hγ t ht).2]
        exact hQ _ (hn t (mem_ball_zero_iff.1 ht))
      · rw [(hγ t ht).1, (hγ t ht).2, hph _ (hm t (mem_ball_zero_iff.1 ht))]
        exact add_sub_cancel _ _
    · refine piece (n := D.n) (D.chart a) (SncPiece.isOpen_offBd D a) (hsm a) (hP a) h₀ hε hε' hsep hC
        (fun t ht h' => hb t ht (h'.trans_le hεr)) (starL _) (fun _ _ => norm_star _)
        (fun _ _ h => isPsh_star h) hS (Q := Q) (fun t ht => ?_) (fun t ht hB => ?_)
      · rw [(hγ t ht).2]
        exact hQ _ (hn _ (by rw [norm_star]; exact mem_ball_zero_iff.1 ht))
      · have hz := hm (star t) (by rw [norm_star]; exact mem_ball_zero_iff.1 ht)
        have e1 : ref.h (conjVec ((D.chart a).γ (t₀ + (ε : ℂ) • star t))) = _ := hrc _
        rw [(hγ t ht).1, (hγ t ht).2, hph _ (SncPiece.conj_mem hz), hO _ ⟨hz, hB⟩, e1]
        exact add_sub_cancel _ _
  choose hks hkp C' c hC' hk using key
  set Cs : ℝ := ∑ j, C' j with hCs
  set cs : ℝ := |Bf| + ∑ j, |c j| with hcs
  have hCle : ∀ j, C' j ≤ Cs := fun j => Finset.single_le_sum (fun i _ => (hC' i).le) (Finset.mem_univ j)
  have hcle : ∀ j, |c j| ≤ ∑ j, |c j| := fun j =>
    Finset.single_le_sum (f := fun j => |c j|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
  have hcs0 : 0 ≤ cs := by positivity
  let Yo : Set M.Xc := {x | ∃ z ∈ D.Xo, M.proj z = x}
  have hYo : ∀ j, ∀ x ∈ (P.chart j).source, x ∈ Yo ↔ P.chart j x ∉ coordDiv (S j) := by
    intro j x hx
    obtain ⟨z, hz, rfl⟩ := M.surj x
    exact (mem_Yo hz).trans (had j z hz hx).not
  have hr1' : ∀ x ∈ Yo, 1 ≤ rf x + cs := by
    rintro _ ⟨z, hz, rfl⟩
    linarith [hr1 z hz]
  have hk' : ∀ j, ∀ t ∈ (P.chart j).target \ coordDiv (S j),
      ph ((P.chart j).symm t) ≤ Cs ∧ -Cs * Real.log (rf ((P.chart j).symm t) + cs) ≤ ph ((P.chart j).symm t) ∧
        ‖fderiv ℝ (fun y => P.q j y + ph ((P.chart j).symm y)) t‖ ≤
          Cs * (rf ((P.chart j).symm t) + cs) ^ Cs * Real.exp ((rf ((P.chart j).symm t) + cs) / 2) := by
    intro j t ht
    have h1 := hr1' _ ((hYo j _ ((P.chart j).map_target ht.1)).2 (by rw [(P.chart j).right_inv ht.1]; exact ht.2))
    obtain ⟨b1, b2, b3⟩ := hk j t (hT j ▸ ht) (rf ((P.chart j).symm t) + cs) (by
      rw [hrf j t ht]
      linarith [(abs_le.1 ((hf j).2 t ht.1)).1, le_abs_self Bf, le_abs_self (c j), hcle j])
    refine ⟨b1.trans (hCle j), le_trans ?_ b2, b3.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (neg_le_neg (hCle j)) (Real.log_nonneg h1)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul (hCle j) (Real.rpow_le_rpow_of_exponent_le h1 (hCle j))
        (Real.rpow_nonneg (by linarith) _) ((hC' j).le.trans (hCle j))) (Real.exp_pos _).le
  have hpt : ∀ x ∈ Yo, ∃ j, x ∈ (P.chart j).source ∧ P.chart j x ∈ (P.chart j).target \ coordDiv (S j) := by
    intro x hx
    obtain ⟨j, hj⟩ := P.cover x
    have hs := P.mid_subset_source j (P.inner_subset_mid j hj)
    exact ⟨j, hs, (P.chart j).map_source hs, (hYo j x hs).1 hx⟩
  have hsmooth : M.atlas.SmoothOn Yo ph := by
    intro k y hy
    obtain ⟨j, hs, ht⟩ := hpt _ hy.2
    have hV : IsOpen ((P.chart j).target \ coordDiv (S j)) :=
      (P.chart j).open_target.sdiff (ReciprocityTheory.AnForm.A.PlurisubharmonicExtension.coordDiv_closed _)
    have h1 : ContDiffOn ℝ ∞ (fun y => ph ((P.chart j).symm y)) ((P.chart j).target \ coordDiv (S j)) := by
      have h2 := hks j
      rw [← hT j] at h2
      exact (h2.sub ((P.q_smooth j).mono Set.diff_subset)).congr fun y _ => by simp
    have h3 : ContDiffAt ℝ ∞ (P.chart j ∘ (M.atlas.chart k).symm) y :=
      (((P.compat j k).1 y ⟨hy.1, hs⟩).restrictScalars (𝕜 := ℝ)).contDiffAt
    have h4 : ∀ᶠ y' in 𝓝 y, (M.atlas.chart k).symm y' ∈ (P.chart j).source :=
      ((M.atlas.chart k).continuousAt_symm hy.1).preimage_mem_nhds ((P.chart j).open_source.mem_nhds hs)
    refine (((h1.contDiffAt (hV.mem_nhds ht)).comp y h3).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [h4] with y' hy'
    simp [(P.chart j).left_inv hy']
  let R : RegChartData M.atlas :=
    { toPotentialCharts := P, S := S, Yo := Yo, mem_Yo := hYo, ph := ph, ph_smooth := hsmooth,
      u_psh := fun j => by rw [hT j]; exact hkp j
      r := fun x => rf x + cs
      one_le_r := hr1'
      f := fun j y => f j y + cs
      f_smooth := fun j => (hf j).1.add contDiffOn_const
      f_bdd := ⟨Bf + cs, fun j y hy => (abs_add_le _ _).trans
        (add_le_add ((hf j).2 y hy) (abs_of_nonneg hcs0).le)⟩
      r_chart := fun j y hy => by rw [hrf j y hy]; ring
      Clog := Cs
      Cph := Cs
      ph_le := fun x hx => by
        obtain ⟨j, hs, ht⟩ := hpt x hx
        have := (hk' j _ ht).1
        rwa [(P.chart j).left_inv hs] at this
      ph_ge := fun x hx => by
        obtain ⟨j, hs, ht⟩ := hpt x hx
        have := (hk' j _ ht).2.1
        rwa [(P.chart j).left_inv hs] at this
      Cgrad := Cs
      grad_le := fun j y hy => (hk' j y hy).2.2 }
  refine exists_tied (A := muLine Hd) hra hrs R hth ?_ fun z hz _ => hph z hz.2
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, ⟨hz, hz.1⟩, rfl⟩
end LevelTowerAlt.Reg

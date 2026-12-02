-- Prove2me | solution 1 for LevelTowerAlt.chart_local_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:07:19.110212+00:00
-- url     : https://prove2.me/submissions/85b030df-f7af-4b2c-b93d-e07843fed356

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartLocalAnalyticTrivializationStatement
import Definitions.hex_d1.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHoloInjDerivInj
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_89.hex_a2.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContDiffAtSmoothOnProj
import Theorems.hex_a8.hex_ee.Thm_LevelTowerAlt_exists_local_inverse
import Theorems.hex_19.hex_b9.Thm_LevelTowerAlt_analyticAt_torusSmul
import Theorems.hex_5a.hex_27.Thm_LevelTowerAlt_proj_torusSmul
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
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
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_e7.hex_48.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_torusSmul_mem_mcPts_69b9195d6243
import Theorems.hex_2f.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Regular_analyticAt_comp_symm_of_holoOn_7994d19dece0
import Theorems.hex_f4.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Regular_contDiffAt_comp_symm_of_smoothOn_ea30a6a65011
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
open Filter Topology Metric
open scoped ContDiff
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open GroundTheory.Heights₂.Heights.Regular (analyticAt_comp_symm_of_holoOn contDiffAt_comp_symm_of_smoothOn)
open LevelTowerAlt
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {P : Ideal (MRing J)} {n : ℕ}
namespace LevelTowerAlt
theorem _root_.solution (hP : IsMultiHomogIdeal P) (M : CxModel P n) {Bd : Set ((Σ k, J k) → ℂ)}
    (χ : SncChart P n Bd) {e : OpenPartialHomeomorph M.Xc (Fin n → ℂ)} (he : IsCompatChart M.atlas e)
    {t : Fin n → ℂ} (ht : t ∈ ball (0 : Fin n → ℂ) 1) (hsrc : M.proj (χ.γ t) ∈ e.source)
    (hT : ∃ (V : Set ((Σ k, J k) → ℂ)) (T : ((Σ k, J k) → ℂ) → Fin n → ℂ), IsOpen V ∧ χ.γ t ∈ V ∧
      AnalyticOnNhd ℂ T V ∧ T (χ.γ t) = t ∧ ∀ z ∈ V ∩ mcPts P, T z ∈ Metric.ball 0 1 ∧
        ∃ c : K → ℂ, (∀ k, c k ≠ 0) ∧ z = torusSmul c (χ.γ (T z))) :
    AnalyticAt ℂ (fun t' => e (M.proj (χ.γ t'))) t ∧
      Function.Bijective (fderiv ℂ (fun t' => e (M.proj (χ.γ t'))) t) := by
  obtain ⟨V, T, hV, htV, hTa, hTt, hTV⟩ := hT
  obtain ⟨U, hU, hxU, s, hs, hsh⟩ := M.sections (M.proj (χ.γ t))
  obtain ⟨c₀, hc₀, hγ⟩ := (M.fibre _ (hs _ hxU).1 _ (χ.mem t ht)).1 (hs _ hxU).2
  set x₀ := M.proj (χ.γ t) with hx₀
  let σ : (Fin n → ℂ) → (Σ k, J k) → ℂ := fun y => torusSmul c₀ (s (e.symm y))
  have hσa : AnalyticAt ℂ σ (e x₀) :=
    analyticAt_torusSmul (fun _ => analyticAt_const)
      (analyticAt_pi_iff.2 fun p => analyticAt_comp_symm_of_holoOn he (hsh p) hxU hsrc)
  have hσ0 : σ (e x₀) = χ.γ t := by
    show torusSmul c₀ (s (e.symm (e x₀))) = _
    rw [e.left_inv hsrc, ← hγ]
  have hΦa : AnalyticAt ℂ (fun y => T (σ y)) (e x₀) :=
    AnalyticAt.comp (g := T) (f := σ) (by rw [hσ0]; exact hTa _ htV) hσa
  have hΦ0 : T (σ (e x₀)) = t := by rw [hσ0, hTt]
  have hFΦ : ∀ᶠ y in 𝓝 (e x₀), e (M.proj (χ.γ (T (σ y)))) = y := by
    have h1 : ∀ᶠ y in 𝓝 (e x₀), y ∈ e.target := e.open_target.mem_nhds (e.map_source hsrc)
    have h2 : ∀ᶠ y in 𝓝 (e x₀), e.symm y ∈ U :=
      (e.continuousAt_symm (e.map_source hsrc)).eventually (hU.mem_nhds (by rw [e.left_inv hsrc]; exact hxU))
    have h3 : ∀ᶠ y in 𝓝 (e x₀), σ y ∈ V := hσa.continuousAt.eventually (hV.mem_nhds (by rw [hσ0]; exact htV))
    filter_upwards [h1, h2, h3] with y h1 h2 h3
    have hm : σ y ∈ mcPts P := VertFactorSmooth.torusSmul_mem_mcPts hP (hs _ h2).1 hc₀
    obtain ⟨hb, c, hc, hz⟩ := hTV _ ⟨h3, hm⟩
    have h4 : M.proj (χ.γ (T (σ y))) = M.proj (σ y) := (M.fibre _ (χ.mem _ hb) _ hm).2 ⟨c, hc, hz⟩
    have h5 : M.proj (σ y) = e.symm y := (proj_torusSmul hP M (hs _ h2).1 hc₀).trans (hs _ h2).2
    rw [h4, h5, e.right_inv h1]
  obtain ⟨g, hga, hg0, hgr, -, hgb⟩ := exists_local_inverse hΦa hFΦ fun y hy y' hy' h => by
    have h' : T (σ y) = T (σ y') := h
    have hy1 : e (M.proj (χ.γ (T (σ y)))) = y := hy
    have hy2 : e (M.proj (χ.γ (T (σ y')))) = y' := hy'
    rw [← hy1, ← hy2, h']
  simp only [hΦ0] at hga hg0 hgr hgb
  have heq : (fun t' => e (M.proj (χ.γ t'))) =ᶠ[𝓝 t] g := by
    have h1 : Tendsto g (𝓝 t) (𝓝 (e x₀)) := hg0 ▸ hga.continuousAt.tendsto
    filter_upwards [hgr, h1.eventually hFΦ] with t' h2 h3
    rw [h2] at h3
    exact h3
  exact ⟨hga.congr heq.symm, by rw [heq.fderiv_eq]; exact hgb⟩
end LevelTowerAlt

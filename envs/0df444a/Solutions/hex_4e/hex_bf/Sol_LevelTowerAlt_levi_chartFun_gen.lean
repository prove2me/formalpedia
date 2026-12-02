-- Prove2me | solution 1 for LevelTowerAlt.levi_chartFun_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:28:51.980576+00:00
-- url     : https://prove2.me/submissions/6f80c93a-226a-4a00-ab37-85bbe3c48402

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_14.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PBoundedGlue
import Definitions.hex_89.hex_a2.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContDiffAtSmoothOnProj
import Definitions.hex_83.hex_88.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContDiffAtLogH
import Definitions.hex_e8.hex_d8.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TiedRegularizationAsymptotic
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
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
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_0a.hex_cf.Thm_LevelTowerAlt_analyticAt_holoOn_proj
import Theorems.hex_8e.hex_4e.Thm_LevelTowerAlt_analyticAt_proj
import Theorems.hex_30.hex_c6.Thm_LevelTowerAlt_continuousAt_proj
import Theorems.hex_66.hex_28.Thm_LevelTowerAlt_levi_add_re
import Theorems.hex_54.hex_77.Thm_LevelTowerAlt_log_h_smul
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_f4.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Regular_contDiffAt_comp_symm_of_smoothOn_ea30a6a65011
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt
open GroundTheory.Heights₂.Heights.Regular (PotentialCharts contDiffAt_comp_symm_of_smoothOn)
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  (D : ComponentData II Ψ K J Ω W) (M : XModel D)
namespace LevelTowerAlt
theorem _root_.solution (P : PotentialCharts M.atlas) (ref : HermLine J) (hth : ThRef M ref P.th)
    {φ : M.Xc → ℝ} (hφ : M.atlas.Smooth φ) {g : (Fin D.n → ℂ) → (Σ k, J k) → ℂ} {t : Fin D.n → ℂ}
    (hg : AnalyticAt ℂ g t) (hm : ∀ᶠ s in 𝓝 t, g s ∈ mcPts (mCoordIdeal D.y)) (k : Fin P.N)
    (hk : M.proj (g t) ∈ (P.chart k).source) (v : Fin D.n → ℂ) :
    levi (fun s => Real.log (ref.h (g s)) + φ (M.proj (g s))) t v =
      levi (P.chartFun φ k) (P.chart k (M.proj (g t))) (fderiv ℂ (fun s => P.chart k (M.proj (g s))) t v) := by
  classical
  set y0 := M.proj (g t) with hy0
  obtain ⟨U, hUo, hyU, hUth, s, hs, hsholo, G1, hG1, hG1eq⟩ := hth y0 y0 (P.th.mem_U y0)
  obtain ⟨W', hWo, hyW, G2, hG2, hG2eq⟩ := P.q_th k y0 y0 ⟨P.th.mem_U y0, hk⟩
  set F : (Fin D.n → ℂ) → Fin D.n → ℂ := fun s' => P.chart k (M.proj (g s')) with hF
  have hFan : AnalyticAt ℂ F t := analyticAt_proj D M (P.compat k) hg hm hk
  have hpc : ContinuousAt (fun s' => M.proj (g s')) t := continuousAt_proj M hg.continuousAt hm
  have hev_set : ∀ᶠ s' in 𝓝 t, M.proj (g s') ∈ U ∩ W' ∩ P.th.U y0 ∩ (P.chart k).source :=
    hpc.preimage_mem_nhds (IsOpen.mem_nhds (((hUo.inter hWo).inter (P.th.isOpen_U y0)).inter (P.chart k).open_source)
      ⟨⟨⟨hyU, hyW⟩, P.th.mem_U y0⟩, hk⟩)
  have hsan : ∀ p, AnalyticAt ℂ (fun s' => s (M.proj (g s')) p) t := fun p =>
    analyticAt_holoOn_proj D M (hsholo p) hg hm hyU
  have hgan : ∀ p, AnalyticAt ℂ (fun s' => g s' p) t := fun p =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : (Σ k, J k) => ℂ) p).analyticAt _).comp hg
  have hs0 := (hs y0 hyU).1
  choose i hi using hs0.1
  have hgt := (M.fibre (s y0) hs0 (g t) hm.self_of_nhds).1 (hs y0 hyU).2
  obtain ⟨c0, hc0, hgt_eq⟩ := hgt
  set c : (Fin D.n → ℂ) → K → ℂ := fun s' k' => g s' ⟨k', i k'⟩ / s (M.proj (g s')) ⟨k', i k'⟩ with hc
  have hct : ∀ k', c t k' = c0 k' := by
    intro k'
    show g t ⟨k', i k'⟩ / s y0 ⟨k', i k'⟩ = c0 k'
    rw [hgt_eq]
    simp only [torusSmul]
    field_simp [hi k']
  have hcan : ∀ k', AnalyticAt ℂ (fun s' => c s' k') t := fun k' => (hgan _).div (hsan _) (hi k')
  have hden : ∀ᶠ s' in 𝓝 t, ∀ k', s (M.proj (g s')) ⟨k', i k'⟩ ≠ 0 := by
    rw [Filter.eventually_all]
    intro k'
    exact (hsan _).continuousAt.eventually_ne (hi k')
  have hslit : ∀ᶠ s' in 𝓝 t, ∀ k', c s' k' / c t k' ∈ Complex.slitPlane := by
    rw [Filter.eventually_all]
    intro k'
    have hcont : ContinuousAt (fun s' => c s' k' / c t k') t := (AnalyticAt.div_const (hcan k') : AnalyticAt ℂ (fun s' => c s' k' / c t k') t).continuousAt
    have h1 : c t k' / c t k' ∈ Complex.slitPlane := by
      rw [div_self (by rw [hct]; exact hc0 k')]; exact Complex.one_mem_slitPlane
    exact hcont.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds h1)
  set G : (Fin D.n → ℂ) → ℂ := fun s' => ∑ k', (ref.a k' : ℂ) * (Complex.log (c s' k' / c t k') + (Real.log ‖c t k'‖ : ℂ)) - G1 (M.proj (g s')) - G2 (M.proj (g s')) with hG
  have hGan : AnalyticAt ℂ G t := by
    have hsum : AnalyticAt ℂ (fun s' => ∑ k', (ref.a k' : ℂ) * (Complex.log (c s' k' / c t k') + (Real.log ‖c t k'‖ : ℂ))) t := by
      have hs' := Finset.analyticAt_sum (𝕜 := ℂ) (c := t)
        (f := fun k' (s' : Fin D.n → ℂ) => (ref.a k' : ℂ) * (Complex.log (c s' k' / c t k') + (Real.log ‖c t k'‖ : ℂ)))
        Finset.univ (fun k' _ => analyticAt_const.mul
          ((AnalyticAt.clog (AnalyticAt.div_const (hcan k')) (hslit.self_of_nhds k')).add analyticAt_const))
      convert hs' using 1
      funext s'
      simp [Finset.sum_apply]
    exact (hsum.sub (analyticAt_holoOn_proj D M hG1 hg hm hyU)).sub (analyticAt_holoOn_proj D M hG2 hg hm hyW)
  have hq : ContDiffAt ℝ 2 (P.chartFun φ k) (F t) := by
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (P.q k) (F t) :=
      (P.q_smooth k).contDiffAt ((P.chart k).open_target.mem_nhds ((P.chart k).map_source hk))
    have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ ∘ (P.chart k).symm) (F t) :=
      GroundTheory.Heights₂.Heights.Regular.contDiffAt_comp_symm_of_smoothOn (P.compat k) isOpen_univ hφ (Set.mem_univ _) hk
    exact (h1.add h2).of_le (WithTop.coe_le_coe.mpr (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤))
  have hcomp : ContDiffAt ℝ 2 (P.chartFun φ k ∘ F) t :=
    hq.comp t (hFan.contDiffAt.restrict_scalars ℝ)
  have hev : ∀ᶠ s' in 𝓝 t, Real.log (ref.h (g s')) + φ (M.proj (g s')) = (P.chartFun φ k ∘ F) s' + (G s').re := by
    filter_upwards [hev_set, hden, hm] with s' hset hd hms
    have hsz := hs _ hset.1.1.1
    obtain ⟨c', hc', hgeq⟩ := (M.fibre (s (M.proj (g s'))) hsz.1 (g s') hms).1 hsz.2
    have hcc : ∀ k', c s' k' = c' k' := fun k' => by
      have h := congrFun hgeq ⟨k', i k'⟩
      simp only [torusSmul] at h
      show g s' ⟨k', i k'⟩ / s (M.proj (g s')) ⟨k', i k'⟩ = c' k'
      rw [h]
      field_simp [hd k']
    have hlog := log_h_smul ref hsz.1.1 hc'
    rw [← hgeq] at hlog
    have e1 := hG1eq _ hset.1.1.1
    have e2 := hG2eq _ ⟨⟨hset.1.1.2, hset.1.2⟩, hset.2⟩
    have hsum : (∑ k', (ref.a k' : ℂ) * (Complex.log (c s' k' / c t k') + (Real.log ‖c t k'‖ : ℂ))).re =
        ∑ k', (ref.a k' : ℝ) * Real.log ‖c' k'‖ := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [hcc, hct]
      simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.add_re, Complex.log_re,
        Complex.ofReal_re, zero_mul, sub_zero]
      rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr (hc' k')) (norm_ne_zero_iff.mpr (hc0 k'))]
      ring
    have hch : (P.chartFun φ k ∘ F) s' = P.q k (F s') + φ (M.proj (g s')) := by
      simp only [Function.comp, GroundTheory.Heights₂.Heights.Regular.PotentialCharts.chartFun, hF]
      rw [(P.chart k).left_inv hset.2]
    rw [hch, hG]
    simp only [Complex.sub_re]
    rw [hsum, hlog]
    simp only [hF]
    linarith
  rw [levi_add_re hcomp hGan hev v, ReciprocityTheory.AnForm.levi_comp v hFan hq]
end LevelTowerAlt

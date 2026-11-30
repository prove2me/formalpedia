-- Prove2me | solution 1 for GlobalTheory.Hk.PsiExc.contour
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:51:35.658268+00:00
-- url     : https://prove2.me/submissions/20fcf94f-6d2c-4bb2-95dd-48531bd2c34b

import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AnalyticAtDslope
import Definitions.hex_ee.hex_24.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassLFunctionFamilyContinuationGrowth
import Definitions.hex_75.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyLogDerivReGtOne
import Definitions.hex_02.hex_35.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LogDerivSubExceptionalLe
import Definitions.hex_62.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TruncatedPerronOfLeTwoVonMangoldt
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumVonMangoldtLeTwoMul
import Definitions.hex_46.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyPsiWithExceptionalZero
import Theorems.hex_d0.hex_48.Thm_GlobalTheory_Hk_PsiExc_shift
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_Hk_PsiExc_one_le_ell
import Theorems.hex_67.hex_b3.Thm_GlobalTheory_Hk_PsiExc_ell_mono
import Theorems.hex_5b.hex_1f.Thm_GlobalTheory_Hk_PsiExc_norm_term_le
import Theorems.hex_fb.hex_0c.Thm_GlobalTheory_Hk_PsiExc_norm_sum_le_of_card
import Theorems.hex_cd.hex_c1.Thm_GlobalTheory_Hk_PsiExc_exists_line
import Theorems.hex_b1.hex_10.Thm_GlobalTheory_Hk_PsiExc_logDeriv_simple
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_58.hex_8f.Thm_GlobalTheory_Hk_LogDerivHalf_one_le_ell
import Theorems.hex_ad.hex_9e.Thm_GlobalTheory_Hk_LogDeriv_logDeriv_F
import Theorems.hex_8d.hex_e6.Thm_GlobalTheory_Hk_RayCont_continuation_growth
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Complex ArithmeticFunction MeasureTheory Filter Topology NumberField GlobalTheory.Hk GlobalTheory.Mem
open scoped Classical
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.PsiExc
namespace GlobalTheory.Hk.PsiExc
theorem _root_.solution (𝓕 : LFam) (χ : AddChar 𝓕.G ℂ) (Z : Finset ℝ) (c₀ C u T d : ℝ) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1 / 20) (hC : 0 < C) (hZ : 𝓕.ExcZ χ c₀ Z) (hu : 2 ≤ u) (hT : 1 ≤ T)
    (hd : d = c₀ / (8 * 𝓕.ell T))
    (hb : ∀ s : ℂ, 1 - c₀ / 2 / 𝓕.ell s.im ≤ s.re → s.re ≤ 3 → (∀ β ∈ Z, s ≠ (β : ℂ)) →
      ‖deriv (𝓕.F χ) s / 𝓕.F χ s - ∑ β ∈ Z, 1 / (s - (β : ℂ))‖ ≤ C * 𝓕.ell s.im ^ 2) :
    ‖(1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T,
        LSeries (𝓕.lamChi χ) (((1 + 1 / Real.log u : ℝ) : ℂ) + t * I) *
          (u : ℂ) ^ (((1 + 1 / Real.log u : ℝ) : ℂ) + t * I) /
          (((1 + 1 / Real.log u : ℝ) : ℂ) + t * I))
      - (if χ = 1 then (u : ℂ) else 0) + ∑ β ∈ Z, (u : ℂ) ^ (β : ℂ) / (β : ℂ)‖ ≤
      18 * ((C * 𝓕.ell T ^ 2 + 2 / d) * u / T) + 4 * (T * (C * 𝓕.ell T ^ 2 + 2 / d) * u ^ (1 - 2 * d))
        + 2 * u ^ (1 - 2 * d) := by
  have hu0 : 0 < u := by linarith
  have hlog : 1 / 2 < Real.log u := by
    have := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num) hu
    linarith
  have hc1 : 1 < 1 + 1 / Real.log u := by
    have : 0 < 1 / Real.log u := by apply one_div_pos.2; linarith
    linarith
  have hc3 : 1 + 1 / Real.log u ≤ 3 := by
    have : 1 / Real.log u ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have huc : u ^ (1 + 1 / Real.log u) ≤ 3 * u := by
    rw [Real.rpow_add hu0, Real.rpow_one, Real.rpow_def_of_pos hu0,
      mul_one_div_cancel (by linarith)]
    have := Real.exp_one_lt_d9
    nlinarith
  generalize 1 + 1 / Real.log u = c at *
  obtain ⟨hcard, hZ1, hZ2⟩ := hZ
  have hl := one_le_ell 𝓕 T
  have hd0 : 0 < d := by rw [hd]; positivity
  have hd1 : d ≤ 1 / 160 := by
    rw [hd, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨σ, hσ1, hσ2, hσ3⟩ := exists_line hcard hd0
  have hβ : ∀ β ∈ Z, 1 / 2 ≤ β := fun β h => by
    have h1 := (hZ1 β h).1
    have h2 : c₀ / 𝓕.ell 0 ≤ c₀ := div_le_self hc₀.le (one_le_ell 𝓕 0)
    linarith
  have hreg : ∀ s : ℂ, σ ≤ s.re → |s.im| ≤ T → 1 - c₀ / 2 / 𝓕.ell s.im ≤ s.re := by
    intro s h1 h2
    have h3 := ell_mono 𝓕 h2
    have h4 := one_le_ell 𝓕 s.im
    have h5 : c₀ / 2 / 𝓕.ell T ≤ c₀ / 2 / 𝓕.ell s.im := by gcongr
    have h6 : c₀ / 2 / 𝓕.ell T = 4 * d := by rw [hd]; field_simp; ring
    linarith
  have hreg' : ∀ s : ℂ, σ ≤ s.re → |s.im| ≤ T → 1 - c₀ / 𝓕.ell s.im ≤ s.re := by
    intro s h1 h2
    have h3 := hreg s h1 h2
    have h4 := one_le_ell 𝓕 s.im
    have h5 : c₀ / 2 / 𝓕.ell s.im ≤ c₀ / 𝓕.ell s.im := by gcongr; linarith
    linarith
  have han : ∀ s : ℂ, σ ≤ s.re → AnalyticAt ℂ (𝓕.F χ) s := fun s hs =>
    (GlobalTheory.Hk.RayCont.continuation_growth 𝓕 χ).1 s (by simp only [Set.mem_setOf_eq]; linarith)
  set Z' := Z.filter (fun β => σ < β) with hZ'
  have h1Z : (1 : ℂ) ∉ Z'.image (fun β : ℝ => (β : ℂ)) := by
    intro h
    obtain ⟨β, h1, h2⟩ := Finset.mem_image.1 h
    have h3 : β = 1 := by exact_mod_cast h2
    have := (hZ1 β (Finset.mem_filter.1 h1).1).2.1
    linarith
  have hM : 0 ≤ C * 𝓕.ell T ^ 2 + 2 / d := by positivity
  have hite : ∀ s : ℂ, s ≠ 1 →
      AnalyticAt ℂ (fun s : ℂ => if χ = 1 then 1 / (s - 1) else (0 : ℂ)) s := by
    intro s hs
    by_cases h : χ = 1
    · simp only [if_pos h]
      exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.2 hs)
    · simp only [if_neg h]
      exact analyticAt_const
  have key := shift
    (fun s => deriv (𝓕.F χ) s / 𝓕.F χ s - (if χ = 1 then 1 / (s - 1) else 0))
    (insert 1 (Z'.image (fun β : ℝ => (β : ℂ))))
    (fun p => if p = 1 then (if χ = 1 then -1 else 0) else 1) u σ c T _ (by linarith) (by linarith)
    (by linarith) hc3 huc (by linarith) hM ?_ ?_ ?_ ?_
  · have e1 : ∀ t : ℝ, -(deriv (𝓕.F χ) ((c : ℂ) + t * I) / 𝓕.F χ ((c : ℂ) + t * I) -
        (if χ = 1 then 1 / (((c : ℂ) + t * I) - 1) else 0)) =
        LSeries (𝓕.lamChi χ) ((c : ℂ) + t * I) := fun t => by
      rw [← (GlobalTheory.Hk.LogDeriv.logDeriv_F 𝓕 χ _ (by simpa using hc1)).2.2.2]
      ring
    simp only [e1] at key
    rw [Finset.sum_insert h1Z, Finset.sum_image (fun a _ b _ h => ofReal_injective h)] at key
    have e2 : ∑ β ∈ Z', (if (β : ℂ) = 1 then (if χ = 1 then -1 else 0) else 1) *
        ((u : ℂ) ^ (β : ℂ) / (β : ℂ)) = ∑ β ∈ Z', (u : ℂ) ^ (β : ℂ) / (β : ℂ) :=
      Finset.sum_congr rfl fun β h => by
        have hne : (β : ℂ) ≠ 1 := fun e => h1Z (Finset.mem_image.2 ⟨β, h, e⟩)
        rw [if_neg hne, one_mul]
    have e3 : (if (1 : ℂ) = 1 then (if χ = 1 then -1 else 0) else 1) *
        ((u : ℂ) ^ (1 : ℂ) / (1 : ℂ)) = -(if χ = 1 then (u : ℂ) else 0) := by
      split_ifs <;> simp_all
    rw [e2, e3] at key
    have hs : u ^ σ ≤ u ^ (1 - 2 * d) := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ2
    have n1 : ‖∑ β ∈ Z.filter (fun β => ¬ σ < β), (u : ℂ) ^ (β : ℂ) / (β : ℂ)‖ ≤
        2 * u ^ (1 - 2 * d) :=
      norm_sum_le_of_card ((Finset.card_filter_le _ _).trans hcard) (by positivity) fun β h =>
        norm_term_le (by linarith) (hβ β (Finset.mem_filter.1 h).1)
          ((not_lt.1 (Finset.mem_filter.1 h).2).trans hσ2)
    rw [← Finset.sum_filter_add_sum_filter_not Z (fun β => σ < β), ← add_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ n1)
    rw [sub_eq_add_neg, add_assoc]
    refine key.trans ?_
    gcongr
  · intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · simp only [one_re, one_im]
      exact ⟨by linarith, hc1, trivial⟩
    · obtain ⟨β, h1, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 h1
      have := (hZ1 β h2).2.1
      simp only [ofReal_re, ofReal_im]
      exact ⟨h3, by linarith, trivial⟩
  · intro s h1 h2 h3 h4
    rw [Finset.mem_insert, not_or] at h4
    have hF : 𝓕.F χ s ≠ 0 := fun h0 => by
      obtain ⟨β, h5, rfl⟩ := hZ2 s (hreg' s h1 h3) h0
      refine h4.2 (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨h5, lt_of_le_of_ne h1 ?_⟩))
      intro e
      have := hσ3 β h5
      rw [e] at this
      simp at this
      linarith
    exact (((han s h1).deriv.div (han s h1) hF).sub (hite s h4.1)).differentiableAt
  · intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · have h1 : σ ≤ (1 : ℂ).re := by simp only [one_re]; linarith
      have hF : 𝓕.F χ 1 ≠ 0 := fun h0 => by
        obtain ⟨β, h5, h6⟩ := hZ2 1 (hreg' 1 h1 (by simp; linarith)) h0
        have h3 : (1 : ℝ) = β := by exact_mod_cast h6
        have := (hZ1 β h5).2.1
        linarith
      refine ⟨_, (han 1 h1).deriv.div (han 1 h1) hF, Eventually.of_forall fun s => ?_⟩
      simp only [if_true, Pi.div_apply]
      split_ifs <;> ring
    · have hp1 : p ≠ 1 := fun e => h1Z (e ▸ hp)
      obtain ⟨β, h1, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 h1
      obtain ⟨g, hg, h⟩ := logDeriv_simple (han β h3.le) (hZ1 β h2).2.2.1 (hZ1 β h2).2.2.2
      refine ⟨_, hg.sub (hite _ hp1), h.mono fun s hs => ?_⟩
      simp only [if_neg hp1, Pi.sub_apply, hs]
      ring
  · intro s h1 h2 h3 h4
    have far : ∀ x : ℝ, d ≤ |σ - x| → d ≤ ‖s - (x : ℂ)‖ := by
      intro x hx
      rcases h4 with h4 | h4
      · refine hx.trans ?_
        have := Complex.abs_re_le_norm (s - (x : ℂ))
        simpa [h4] using this
      · have := Complex.abs_im_le_norm (s - (x : ℂ))
        simp only [sub_im, ofReal_im, sub_zero, h4] at this
        linarith
    have inv : ∀ x : ℝ, d ≤ |σ - x| → ‖1 / (s - (x : ℂ))‖ ≤ 1 / d := by
      intro x hx
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le hd0 (far x hx)
    have b1 := hb s (hreg s h1 h3) (h2.trans hc3) fun β h e => by
      have := far β (hσ3 β h)
      rw [e] at this
      simp at this
      linarith
    have b2 : ‖∑ β ∈ Z, 1 / (s - (β : ℂ))‖ ≤ 1 / d :=
      norm_sum_le_of_card hcard (by positivity) fun β h => inv β (hσ3 β h)
    have b3 : ‖(if χ = 1 then 1 / (s - 1) else 0 : ℂ)‖ ≤ 1 / d := by
      split_ifs
      · simpa using inv 1 (le_abs.2 (Or.inr (by linarith)))
      · simp [hd0.le]
    have b4 : C * 𝓕.ell s.im ^ 2 ≤ C * 𝓕.ell T ^ 2 := by
      have := ell_mono 𝓕 h3
      have := one_le_ell 𝓕 s.im
      gcongr
    have b5 := norm_sub_le (deriv (𝓕.F χ) s / 𝓕.F χ s) (if χ = 1 then 1 / (s - 1) else 0 : ℂ)
    have b6 := norm_add_le (deriv (𝓕.F χ) s / 𝓕.F χ s - ∑ β ∈ Z, 1 / (s - (β : ℂ)))
      (∑ β ∈ Z, 1 / (s - (β : ℂ)))
    rw [sub_add_cancel] at b6
    have b7 : 2 / d = 1 / d + 1 / d := by ring
    linarith
end GlobalTheory.Hk.PsiExc

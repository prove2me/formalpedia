-- Prove2me | solution 1 for GlobalTheory.Hk.PsiExc.psi_exceptional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:56:47.413796+00:00
-- url     : https://prove2.me/submissions/02245a03-50f3-4d5f-b619-280209f45ae6

import Mathlib
import Definitions.hex_40.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LamIdealOfNotPrimePow
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AnalyticAtDslope
import Definitions.hex_ee.hex_24.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassLFunctionFamilyContinuationGrowth
import Definitions.hex_75.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyLogDerivReGtOne
import Definitions.hex_02.hex_35.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LogDerivSubExceptionalLe
import Definitions.hex_62.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TruncatedPerronOfLeTwoVonMangoldt
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumVonMangoldtLeTwoMul
import Definitions.hex_46.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RayClassFamilyPsiWithExceptionalZero
import Theorems.hex_55.hex_bd.Thm_GlobalTheory_Hk_PsiExc_norm_lamChi_le
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_Hk_PsiExc_one_le_ell
import Theorems.hex_5b.hex_1f.Thm_GlobalTheory_Hk_PsiExc_norm_term_le
import Theorems.hex_fb.hex_0c.Thm_GlobalTheory_Hk_PsiExc_norm_sum_le_of_card
import Theorems.hex_a7.hex_69.Thm_GlobalTheory_Hk_PsiExc_contour
import Theorems.hex_ea.hex_48.Thm_GlobalTheory_Hk_PsiExc_norm_psi_le
import Theorems.hex_64.hex_94.Thm_GlobalTheory_Hk_PsiExc_const_le
import Theorems.hex_73.hex_2f.Thm_GlobalTheory_Hk_PsiExc_rpow_le
import Theorems.hex_57.hex_29.Thm_GlobalTheory_Hk_PsiExc_total_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_6b.Thm_GlobalTheory_Hk_LogDerivHalf_logDeriv_sub_exceptional_le
import Theorems.hex_75.hex_69.Thm_GlobalTheory_Hk_LogDerivHalf_norm_lamChi_le
import Theorems.hex_58.hex_8f.Thm_GlobalTheory_Hk_LogDerivHalf_one_le_ell
import Theorems.hex_1c.hex_43.Thm_GlobalTheory_Hk_LogDeriv_norm_lamChi_le
import Theorems.hex_6a.hex_a2.Thm_GlobalTheory_PerronCoeff_truncated_perron_of_le_two_vonMangoldt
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
theorem _root_.solution : ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ 1 / 20 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (𝓕 : LFam) (χ : AddChar 𝓕.G ℂ) (Z : Finset ℝ) (u : ℝ), 𝓕.ExcZ χ c₀ Z → 2 ≤ u → Real.log 𝓕.B ≤ Real.sqrt (Real.log u) → ‖𝓕.psi χ u - (if χ = 1 then (u : ℂ) else 0) + ∑ β ∈ Z, (u : ℂ) ^ (β : ℂ) / (β : ℂ)‖ ≤ C * u * Real.exp (-c * Real.sqrt (Real.log u)) := by
  intro c₀ hc₀ hc₁
  obtain ⟨C, hC, H⟩ := GlobalTheory.Hk.LogDerivHalf.logDeriv_sub_exceptional_le c₀ hc₀ hc₁
  obtain ⟨P, hP, HP⟩ := GlobalTheory.PerronCoeff.truncated_perron_of_le_two_vonMangoldt
  set δ := c₀ / 32 with hδ
  have hδ0 : 0 < δ := by positivity
  set K := 9 * C + 48 / c₀ with hK
  have hK0 : 0 < K := by positivity
  refine ⟨δ / 2, 14 + (2 * P + 22 * K + 2) * (24 * (2 / δ) ^ 4), by positivity, by positivity, ?_⟩
  intro 𝓕 χ Z u hZ hu hB
  have hu0 : 0 < u := by linarith
  have hlog : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hW2 : Real.sqrt (Real.log u) ^ 2 = Real.log u := Real.sq_sqrt hlog
  have hW0 : 0 ≤ Real.sqrt (Real.log u) := Real.sqrt_nonneg _
  generalize Real.sqrt (Real.log u) = W at *
  have hE := Real.exp_pos (-(δ / 2) * W)
  have hQ : 0 ≤ (2 * P + 22 * K + 2) * (24 * (2 / δ) ^ 4) := by positivity
  rcases le_total (δ * W) 1 with h | h
  · have n1 := norm_psi_le 𝓕 χ hu0.le
    have n2 : ‖(if χ = 1 then (u : ℂ) else 0)‖ ≤ u := by
      split_ifs
      · simp [abs_of_pos hu0]
      · simp [hu0.le]
    have n3 : ‖∑ β ∈ Z, (u : ℂ) ^ (β : ℂ) / (β : ℂ)‖ ≤ 2 * u :=
      norm_sum_le_of_card hZ.1 (by positivity) fun β hβ => by
        have h1 := (hZ.2.1 β hβ).1
        have h2 : c₀ / 𝓕.ell 0 ≤ c₀ := div_le_self hc₀.le (one_le_ell 𝓕 0)
        simpa using norm_term_le (u := u) (β := β) (σ := 1) (by linarith) (by linarith)
          (hZ.2.1 β hβ).2.1.le
    have n4 := norm_sub_le (𝓕.psi χ u) (if χ = 1 then (u : ℂ) else 0)
    refine (norm_add_le _ _).trans ?_
    have n5 := Real.add_one_le_exp (-(δ / 2) * W)
    have n6 : 1 / 2 ≤ Real.exp (-(δ / 2) * W) := by linarith
    have n7 := mul_le_mul_of_nonneg_left n6 hu0.le
    have n8 := mul_nonneg hQ (mul_pos hu0 hE).le
    nlinarith
  have hδ1 : δ ≤ 1 := by linarith
  have hW1 : 1 ≤ W := by nlinarith
  set T := Real.exp (δ * W) with hT
  have hT2 : 2 ≤ T := by
    have := Real.add_one_le_exp (δ * W)
    linarith
  have hTu : T ≤ u := by
    rw [hT, ← Real.le_log_iff_exp_le hu0, ← hW2]
    nlinarith
  have hl1 := one_le_ell 𝓕 T
  have hl : 𝓕.ell T ≤ 3 * W := by
    have hB4 := 𝓕.B_ge
    have e : 𝓕.ell T ≤ Real.log (𝓕.B * (2 * T)) := by
      refine Real.log_le_log (by positivity) ?_
      rw [abs_of_pos (by linarith)]
      gcongr
      linarith
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      hT, Real.log_exp] at e
    have := Real.log_two_lt_d9
    nlinarith
  have A := HP (𝓕.lamChi χ) u T (norm_lamChi_le 𝓕 χ) hT2 hTu
  have B := contour 𝓕 χ Z c₀ C u T _ hc₀ hc₁ hC hZ hu (by linarith) rfl (H 𝓕 χ Z hZ)
  have gen : ∀ a v m z : ℂ, ‖a - m + z‖ ≤ ‖a - v‖ + ‖v - m + z‖ := fun a v m z => by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    congr 1; ring
  refine ((gen _ _ _ _).trans (add_le_add A B)).trans ?_
  exact total_le hδ0 hP hK0 (by positivity) hu0 hW1 hW2 hT hT2 hTu (const_le hc₀ hC hl1 hl hW1)
    (rpow_le hc₀ hu0 hl1 hl hW0 hW2)
end GlobalTheory.Hk.PsiExc

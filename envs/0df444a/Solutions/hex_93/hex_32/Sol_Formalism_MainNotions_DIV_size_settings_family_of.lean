-- Prove2me | solution 1 for Formalism.MainNotions.DIV.size_settings_family_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:54:50.707969+00:00
-- url     : https://prove2.me/submissions/6f63a48a-908c-4993-b396-d41ffe4c3b78

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
import Theorems.hex_17.hex_93.Thm_Formalism_MainNotions_DIV_sizes_family_eventually
import Theorems.hex_33.hex_b2.Thm_Formalism_MainNotions_DIV_CYL_nonneg
import Theorems.hex_c9.hex_2b.Thm_Formalism_MainNotions_DIV_size_setting_of_bounds
import Theorems.hex_51.hex_d6.Thm_Formalism_MainNotions_FamP_parT_Cb
import Theorems.hex_8a.hex_c4.Thm_Formalism_MainNotions_FamP_params_CYL
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (hTu : Formalism.MainNotions.TuSize Fm) (CP AP Cq : ℝ)
    (h0 : ∀ x (_ : Fm.x1 < x) (i : Fm.Ix x), 0 ≤ placeRankTwoOne.PP (Fm.D x i) (Fm.L x i) CP AP)
    (hPP : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), placeRankTwoOne.PP (Fm.D x i) (Fm.L x i) CP AP ≤ (Fm.parT x hx i).PP)
    (hCq : Cq ≤ 2 * Fm.Ct + 5) (hCb : Fm.Ct ≤ Fm.Cb) (hCP3 : 10 ^ 3 ≤ CP) (hAP : 12 ≤ AP) :
    placeRankTwoOne.SlopeSettingFamily Fm (Fm.CYL + 1) CP AP Cq := by
  obtain ⟨xs, hs⟩ := sizes_family_eventually Fm hTu
  have he : 0 < eps := by
    obtain ⟨i⟩ := Fm.Ix_zero
    rw [← Fm.L_eps 0 i]; exact (Fm.L 0 i).sc.eps_pos
  refine ⟨max xs (max (Fm.x1 + 1) (max 4 (max ((3 : ℝ) ^ (4 / eps)) ((CP ^ 20) ^ (1 / eps))))),
    fun x hx i hK j h1 h2 => ?_⟩
  have a1 : xs ≤ x := le_trans (le_max_left _ _) hx
  have hx' := le_trans (le_max_right _ _) hx
  have a2 : Fm.x1 < x := lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_left _ _) hx')
  have hx'' := le_trans (le_max_right _ _) hx'
  have a3 : 4 ≤ x := le_trans (le_max_left _ _) hx''
  have hx''' := le_trans (le_max_right _ _) hx''
  have a4 : (3 : ℝ) ^ (4 / eps) ≤ x := le_trans (le_max_left _ _) hx'''
  have a5 : (CP ^ 20) ^ (1 / eps) ≤ x := le_trans (le_max_right _ _) hx'''
  have hZ : CP ^ 20 ≤ zBase (Fm.L x i) := by
    have hC0 : (0 : ℝ) ≤ CP ^ 20 := by positivity
    have e1 : CP ^ 20 = ((CP ^ 20) ^ (1 / eps)) ^ eps := by
      rw [← Real.rpow_mul hC0, one_div, inv_mul_cancel₀ he.ne', Real.rpow_one]
    have e2 : ((CP ^ 20) ^ (1 / eps)) ^ eps ≤ x ^ eps :=
      Real.rpow_le_rpow (Real.rpow_nonneg hC0 _) a5 he.le
    have hL : (Fm.L x i).sc.L = x ^ eps := by
      unfold Scale.L; rw [Fm.L_x x i a2, Fm.L_eps x i]
    have hf1 : (1 : ℝ) ≤ (Fm.D x i).R.f := by
      have : 1 ≤ (Fm.D x i).R.f := by
        unfold Ranks.f Ranks.n; have := (Fm.D x i).R.ord_pos; omega
      exact_mod_cast this
    have hr1 : (1 : ℝ) ≤ (Fm.D x i).R.r := by
      have : 1 ≤ (Fm.D x i).R.r := by
        unfold Ranks.r; have := (Fm.D x i).R.m_add_three_le_k; have := (Fm.D x i).R.two_le_m; omega
      exact_mod_cast this
    have hxe : 0 ≤ x ^ eps := Real.rpow_nonneg (by linarith) _
    have hfr : (1 : ℝ) ≤ ((Fm.D x i).R.f : ℝ) * (Fm.D x i).R.r := by nlinarith
    unfold zBase; rw [hL]
    calc CP ^ 20 ≤ x ^ eps := e1 ▸ e2
      _ ≤ ((Fm.D x i).R.f : ℝ) * (Fm.D x i).R.r * x ^ eps := le_mul_of_one_le_left hxe hfr
  refine size_setting_of_bounds _ _ (Fm.params x a2 i) (Fm.parT x a2 i) (Fm.sizes x a2 i) hK _ (hs x a1 a2 i) _ CP AP Cq ?_ ?_
    (h0 x a2 i) (hPP x a2 i) ?_ ?_ hCP3 hZ hAP ?_ ?_ j h1 h2
  · rw [Fm.params_CYL x a2 i]
  · have := CYL_nonneg Fm; linarith
  · rw [Fm.Ct_eq x i, Fm.parT_Cb x a2 i]; exact hCb
  · rw [Fm.Ct_eq x i]; exact hCq
  · rw [Fm.L_x x i a2]; exact a3
  · rw [Fm.L_x x i a2, Fm.L_eps x i]
    have h3 : ((3 : ℝ) ^ (4 / eps)) ^ (eps / 4) = 3 := by
      rw [← Real.rpow_mul (by norm_num)]
      have : 4 / eps * (eps / 4) = 1 := by field_simp
      rw [this, Real.rpow_one]
    calc (3 : ℝ) = ((3 : ℝ) ^ (4 / eps)) ^ (eps / 4) := h3.symm
      _ ≤ x ^ (eps / 4) := Real.rpow_le_rpow (by positivity) a4 (by positivity)
end Formalism.MainNotions.DIV

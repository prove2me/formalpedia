-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.le_and_half_le_prod_one_sub_exp_neg_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:44:54.816995+00:00
-- url     : https://prove2.me/submissions/fa634b89-71b7-42fb-beb8-c470f9b8cbe3

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {a b' k Q Y La N1 A0 m M : ℝ} (hk : 5 ≤ k) (hQ : 1 ≤ Q) (hY : 1 ≤ Y) (hN1 : 1 ≤ N1) (hLa : 24 ≤ La)
    (hb : 0 < b') (hab : k * Y * La * b' ≤ a) (hkQ : k ^ 3 * Q ≤ b') (hA0 : a / (2 * Q) ≤ A0) (hm0 : 0 ≤ m)
    (hm : m ≤ b' / (k * Q * Y)) (hM0 : 0 ≤ M) (hM : M < m + 1) :
    M ≤ A0 * N1 * La / k ∧
      1 / 2 ≤ (1 - Real.exp (-La / 8)) * (1 - Real.exp (-La / 3)) * (1 - (k - 1) * M / A0) := by
  have hk0 : 0 < k := by linarith
  have hQ0 : 0 < Q := by linarith
  have hY0 : 0 < Y := by linarith
  have hkQ0 : 0 < k * Q := mul_pos hk0 hQ0

  have h1 : m * (k * Q * Y) ≤ b' := (le_div_iff₀ (mul_pos hkQ0 hY0)).mp hm
  have h2 : m * (k * Q) ≤ b' := by
    have : m * (k * Q) * 1 ≤ m * (k * Q) * Y := mul_le_mul_of_nonneg_left hY (mul_nonneg hm0 hkQ0.le)
    nlinarith

  have h3 : k * Q ≤ b' := by
    have hk2 : 1 ≤ k ^ 2 := by nlinarith
    have : k * Q * 1 ≤ k * Q * k ^ 2 := mul_le_mul_of_nonneg_left hk2 hkQ0.le
    nlinarith
  have h4 : M * (k * Q) ≤ 2 * b' := by
    have : M * (k * Q) ≤ (m + 1) * (k * Q) := mul_le_mul_of_nonneg_right hM.le hkQ0.le
    linarith

  have h5 : 120 * b' ≤ a := by
    have e1 : 5 ≤ k * Y := by nlinarith
    have e2 : 120 ≤ k * Y * La := by nlinarith
    have : 120 * b' ≤ k * Y * La * b' := mul_le_mul_of_nonneg_right e2 hb.le
    linarith
  have h6 : a ≤ A0 * (2 * Q) := (div_le_iff₀ (by linarith)).mp hA0
  have hA0pos : 0 < A0 := by
    have : 0 < A0 * (2 * Q) := by linarith
    by_contra hneg
    have hle : A0 ≤ 0 := not_lt.mp hneg
    have : A0 * (2 * Q) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (by linarith)
    linarith
  constructor
  · rw [le_div_iff₀ hk0]
    have e1 : 24 ≤ N1 * La := by nlinarith
    have e2 : A0 * 24 ≤ A0 * (N1 * La) := mul_le_mul_of_nonneg_left e1 hA0pos.le
    have e3 : (M * k) * Q ≤ (A0 * N1 * La) * Q := by
      have : A0 * 24 * Q ≤ A0 * (N1 * La) * Q := mul_le_mul_of_nonneg_right e2 hQ0.le
      nlinarith
    exact le_of_mul_le_mul_right e3 hQ0
  · have hx : (k - 1) * M / A0 ≤ 1 / 30 := by
      rw [div_le_iff₀ hA0pos]
      have e1 : (k - 1) * M ≤ k * M := by nlinarith
      have e3 : (k * M) * Q ≤ (1 / 30 * A0) * Q := by nlinarith
      have := le_of_mul_le_mul_right e3 hQ0
      linarith
    have he1 : Real.exp (-La / 8) ≤ 1 / 4 := by
      have a1 : Real.exp (-La / 8) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
      have a2 : (4 : ℝ) ≤ Real.exp 3 := by have := Real.add_one_le_exp (3 : ℝ); linarith
      have a3 : Real.exp (-3) = (Real.exp 3)⁻¹ := Real.exp_neg 3
      have a4 : (Real.exp 3)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) a2
      rw [a3] at a1
      linarith [a1, a4, (by norm_num : (4 : ℝ)⁻¹ = 1 / 4)]
    have he2 : Real.exp (-La / 3) ≤ 1 / 9 := by
      have a1 : Real.exp (-La / 3) ≤ Real.exp (-8) := Real.exp_le_exp.mpr (by linarith)
      have a2 : (9 : ℝ) ≤ Real.exp 8 := by have := Real.add_one_le_exp (8 : ℝ); linarith
      have a3 : Real.exp (-8) = (Real.exp 8)⁻¹ := Real.exp_neg 8
      have a4 : (Real.exp 8)⁻¹ ≤ (9 : ℝ)⁻¹ := inv_anti₀ (by norm_num) a2
      rw [a3] at a1
      linarith [a1, a4, (by norm_num : (9 : ℝ)⁻¹ = 1 / 9)]
    have u1 : 3 / 4 ≤ 1 - Real.exp (-La / 8) := by linarith
    have u2 : 8 / 9 ≤ 1 - Real.exp (-La / 3) := by linarith
    have u3 : 29 / 30 ≤ 1 - (k - 1) * M / A0 := by linarith
    have v1 : (3 / 4 : ℝ) * (8 / 9) ≤ (1 - Real.exp (-La / 8)) * (1 - Real.exp (-La / 3)) :=
      mul_le_mul u1 u2 (by norm_num) (by linarith)
    have v2 : (3 / 4 : ℝ) * (8 / 9) * (29 / 30) ≤
        (1 - Real.exp (-La / 8)) * (1 - Real.exp (-La / 3)) * (1 - (k - 1) * M / A0) :=
      mul_le_mul v1 u3 (by norm_num) (by linarith)
    linarith [v2, (by norm_num : (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) * (8 / 9) * (29 / 30))]
end Formalism.MainNotions.ColumnSystems.Pf

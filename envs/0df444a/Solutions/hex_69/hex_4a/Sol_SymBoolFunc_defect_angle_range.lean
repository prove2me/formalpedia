-- Prove2me | solution 1 for SymBoolFunc.defect_angle_range
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:52:51.001034+00:00
-- url     : https://prove2.me/submissions/2c904e32-c136-4e89-9670-734071d9c134

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Theorems.hex_92.hex_d2.Thm_SymBoolFunc_defectAngle_bounds
import Theorems.hex_13.hex_b5.Thm_SymBoolFunc_eventually_scale_comparison

section

namespace SymBoolFunc

open Filter

theorem ellOf_gt_one (n : ℕ) : 1 < ellOf n := by
  rw [ellOf, Real.lt_log_iff_exp_lt (by positivity)]
  have := Real.exp_one_lt_d9
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem WorkingBlock.ranges_of_scale {S : Standing Λs n} {C : CentralData S} (W : WorkingBlock C)
    (hM : 2 ≤ scaleM Λs n) (hR : 0 < scaleR Λs n)
    (h1 : (scaleM Λs n : ℝ) ^ 3 * scaleR Λs n ≤ n)
    (h2 : (n : ℝ) ≤ 4 * (scaleM Λs n : ℝ) ^ 3 * scaleR Λs n)
    (hr : (deficitScale Λs n : ℝ) = scaleM Λs n * scaleR Λs n) :
    1 ≤ W.w ∧
      cOne ^ 2 / 4 * W.w ^ 2 * deficitScale Λs n ≤ W.bigS ∧
      W.bigS ≤ cOne ^ 2 * W.w ^ 2 * deficitScale Λs n ∧
      cOne * W.w / (4 * scaleM Λs n) ≤ W.kappa ∧ W.kappa ≤ cOne * W.w / scaleM Λs n := by
  set M := (scaleM Λs n : ℝ) with hMdef
  set R := scaleR Λs n
  have hMR : (2 : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast hM
  have hc1 : 0 < cOne := by unfold cOne; positivity
  have hu0 : 0 < uZero Λs n := by unfold uZero; positivity
  have hn : (0 : ℝ) < n := by
    have : (0 : ℝ) < M ^ 3 * R := by positivity
    linarith
  have hlong := W.long
  have hw : (W.u : ℝ) = W.w * uZero Λs n := by
    rw [WorkingBlock.w]; field_simp
  have hw1 : 1 ≤ W.w := by
    rw [WorkingBlock.w, le_div_iff₀ hu0]
    have : ((n - 2 * W.t : ℕ) : ℝ) = W.u := rfl
    linarith
  have hwpos : 0 < W.w := by linarith
  have hu0e : uZero Λs n = cOne * M ^ 2 * R := rfl
  refine ⟨hw1, ?_, ?_, ?_, ?_⟩
  · rw [WorkingBlock.bigS, hw, hu0e, hr, le_div_iff₀ hn]
    have : 0 ≤ cOne ^ 2 * W.w ^ 2 * M ^ 4 * R ^ 2 / 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2
      (by positivity : (0 : ℝ) ≤ cOne ^ 2 * W.w ^ 2 * M * R / 4)]
  · rw [WorkingBlock.bigS, hw, hu0e, hr, div_le_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cOne ^ 2 * W.w ^ 2 * M * R)]
  · rw [WorkingBlock.kappa, hw, hu0e, div_le_div_iff₀ (by positivity) hn]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ cOne * W.w)]
  · rw [WorkingBlock.kappa, hw, hu0e, div_le_div_iff₀ hn (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cOne * W.w)]

/-- Equation `eq:defect-angle-range`: if `u ≤ n/128`, then `1.99 κ ≤ α_t ≤ 2.02 κ`. -/
theorem defect_angle_range__sol :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n) (C : CentralData S)
      (W : WorkingBlock C), (W.u : ℝ) ≤ n / 128 →
      1.99 * W.kappa ≤ defectAngle n W.t ∧ defectAngle n W.t ≤ 2.02 * W.kappa := by
  have hc1 : 0 < cOne := by unfold cOne; positivity
  filter_upwards [eventually_ge_atTop (max 1 (64 / (0.000009 * cOne ^ 2)))] with Λs hΛ
  have hΛ1 : 1 ≤ Λs := le_trans (le_max_left _ _) hΛ
  have hΛ2 : 64 / (0.000009 * cOne ^ 2) ≤ Λs := le_trans (le_max_right _ _) hΛ
  filter_upwards [eventually_scale_comparison hΛ1, eventually_ge_atTop 2] with n hsc hn2
  obtain ⟨hM2, h1, h2, hΛlo, _, hreq⟩ := hsc
  intro S C W hu
  have hℓ1 := ellOf_gt_one n
  have hRe : scaleR Λs n = scaleLam Λs n * ellOf n := by
    rw [show scaleLam Λs n = scaleR Λs n / ellOf n from rfl]; field_simp
  have hR : 0 < scaleR Λs n := by rw [hRe]; nlinarith
  obtain ⟨hw1, -, -, hκ1, -⟩ := W.ranges_of_scale hM2 hR h1 h2 (by rw [hreq, hRe]; ring)
  have hb := defectAngle_bounds hn2 W.two_t_lt hu
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have hκ : W.kappa = (W.u : ℝ) / n := rfl
  set M := (scaleM Λs n : ℝ) with hMdef
  have hM2R : (2 : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast hM2
  -- the logarithmic error is at most 0.003 κ
  have herr : Real.sqrt (8 * Real.log (n + 1) / n) ≤ 0.003 * W.kappa := by
    have hκlo : cOne / (4 * M) ≤ W.kappa := by
      refine le_trans ?_ hκ1
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    have hlog : Real.log (n + 1) ≤ ellOf n := Real.log_le_log (by linarith) (by linarith)
    have hn3 : M ^ 3 * Λs * ellOf n ≤ n := by
      have : M ^ 3 * scaleR Λs n ≤ n := h1
      rw [hRe] at this
      have hΛ' : Λs * ellOf n ≤ scaleLam Λs n * ellOf n := by gcongr
      nlinarith [pow_pos (by linarith : (0 : ℝ) < M) 3]
    have hA : 8 * Real.log (n + 1) / n ≤ 8 / (M ^ 3 * Λs) := by
      rw [div_le_div_iff₀ hn0 (by positivity)]
      nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ n + 1)]
    have hB : 8 / (M ^ 3 * Λs) ≤ (0.003 * (cOne / (4 * M))) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 64 ≤ 0.000009 * cOne ^ 2 * Λs := by
        rwa [div_le_iff₀ (by positivity), mul_comm] at hΛ2
      have e : (0.003 * (cOne / (4 * M))) ^ 2 * (M ^ 3 * Λs) =
          0.000009 * cOne ^ 2 * Λs * M / 16 := by
        field_simp; ring
      rw [e]
      nlinarith
    calc Real.sqrt (8 * Real.log (n + 1) / n) ≤ Real.sqrt ((0.003 * (cOne / (4 * M))) ^ 2) :=
          Real.sqrt_le_sqrt (hA.trans hB)
      _ = 0.003 * (cOne / (4 * M)) := Real.sqrt_sq (by positivity)
      _ ≤ 0.003 * W.kappa := by gcongr
  have hu' : ((n - 2 * W.t : ℕ) : ℝ) = W.u := rfl
  rw [hu'] at hb
  have e1 : 1.99 * (W.u : ℝ) / n = 1.99 * W.kappa := by rw [hκ]; ring
  have e2 : 2.017 * (W.u : ℝ) / n = 2.017 * W.kappa := by rw [hκ]; ring
  rw [e1, e2] at hb
  constructor
  · exact hb.1
  · linarith [hb.2]

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.defect_angle_range__sol := @SymBoolFunc.defect_angle_range__sol

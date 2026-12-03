-- Prove2me | solution 1 for FZEchelon.NormalDemand.iota_deriv_limit
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:21:56.528471+00:00
-- url     : https://prove2.me/submissions/d704f353-1501-4b36-9a49-a327dbe196ca

import Mathlib
import Definitions.hex_d5.hex_30.Def_FZEchelon_NormalDemand_Model
import Theorems.hex_c5.hex_73.Thm_FZEchelon_NormalDemand_Theta_deriv
import Theorems.hex_f6.hex_5a.Thm_BlackScholesModel_gaussianReal_Iic_eq_stdNormalCDF
import Theorems.hex_58.hex_7b.Thm_BlackScholesModel_stdNormalCDF_neg
import Theorems.hex_9b.hex_54.Thm_BlackScholesModel_stdNormalCDF_upper_tail_le_pdf

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter Topology
open FZEchelon.NormalDemand FZEchelon.NormalDemand.Data

private lemma iota_pdf_formula (x : ℝ) :
    stdNormalPDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
  change gaussianPDFReal 0 1 x = _
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

private lemma iota_pdf_even (x : ℝ) : stdNormalPDF (-x) = stdNormalPDF x := by
  simp only [iota_pdf_formula, neg_sq]

private lemma iota_pdf_bsm (x : ℝ) : stdNormalPDF x = BlackScholesModel.stdNormalPDF x := by
  rw [iota_pdf_formula]
  unfold BlackScholesModel.stdNormalPDF
  simp only [one_div]
  congr 2 <;> ring

private lemma iota_cdf_bsm (x : ℝ) : stdNormalCDF x = BlackScholesModel.stdNormalCDF x := by
  exact (cdf_eq_real (gaussianReal 0 1) x).trans
    (BlackScholesModel.gaussianReal_Iic_eq_stdNormalCDF x)

private lemma iota_left_tail_bound (x : ℝ) (hx : 1 ≤ x) :
    0 ≤ stdNormalCDF (-x) ∧ stdNormalCDF (-x) ≤ stdNormalPDF x := by
  simpa only [iota_cdf_bsm, BlackScholesModel.stdNormalCDF_neg, iota_pdf_bsm] using
    BlackScholesModel.stdNormalCDF_upper_tail_le_pdf x hx

private lemma iota_theta_negative_limit : Tendsto (fun x : ℝ => Theta (-x)) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hlin : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hg0 : Tendsto (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) atTop (𝓝 0) :=
    (exp_neg_mul_sq_isLittleO_exp_neg (b := (1 / 2 : ℝ)) (by norm_num)).tendsto_zero_of_tendsto hlin
  have hg1 : Tendsto (fun x : ℝ => x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := (1 / 2 : ℝ))
        (by norm_num) (1 : ℝ)).tendsto_zero_of_tendsto hhalf
  have hpdf : Tendsto stdNormalPDF atTop (𝓝 0) := by
    rw [show stdNormalPDF = (fun x : ℝ =>
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) from
      funext iota_pdf_formula]
    simpa only [mul_zero] using hg0.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have hxpdf : Tendsto (fun x : ℝ => x * stdNormalPDF x) atTop (𝓝 0) := by
    have h := hg1.const_mul (Real.sqrt (2 * Real.pi))⁻¹
    simpa only [iota_pdf_formula, mul_zero, zero_mul, mul_assoc, mul_left_comm, mul_comm] using h
  have hbound : Tendsto (fun x : ℝ => x * stdNormalPDF x + stdNormalPDF x) atTop (𝓝 0) := by
    simpa only [zero_add] using hxpdf.add hpdf
  apply squeeze_zero_norm' _ hbound
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := le_trans zero_le_one hx
  have htail := iota_left_tail_bound x hx
  have hpdf0 : 0 ≤ stdNormalPDF x := gaussianPDFReal_nonneg 0 1 x
  change ‖(-x) * stdNormalCDF (-x) + stdNormalPDF (-x)‖ ≤
    x * stdNormalPDF x + stdNormalPDF x
  calc
    _ ≤ ‖(-x) * stdNormalCDF (-x)‖ + ‖stdNormalPDF (-x)‖ := norm_add_le _ _
    _ = x * stdNormalCDF (-x) + stdNormalPDF x := by
      simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hx0,
        abs_of_nonneg htail.1, abs_of_nonneg hpdf0, iota_pdf_even]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left htail.2 hx0) le_rfl

theorem solution (D : Data) (hσ : 0 < D.σ) (hhd : 0 < D.hd) (hhr : 0 < D.hr)
    (hpr : 0 < D.pr) (hL : 1 ≤ D.L) (hx : ∀ x, D.R D.xstar ≤ D.R x) :
    (∀ x : ℝ, HasDerivAt D.iota (-stdNormalCDF (D.tau1 x)) x) ∧
      Tendsto D.iota atTop (𝓝 0) := by
  have hLpos : (0 : ℝ) < D.L := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  have hsL : 0 < D.sd D.L := mul_pos (Real.sqrt_pos.2 hLpos) hσ
  constructor
  · intro x
    have htau : HasDerivAt D.tau1 (-1 / D.sd D.L) x := by
      change HasDerivAt (fun y : ℝ => -(y - (D.xstar + D.mean D.L)) / D.sd D.L)
        (-1 / D.sd D.L) x
      exact (((hasDerivAt_id x).sub_const (D.xstar + D.mean D.L)).neg.div_const (D.sd D.L))
    have h := ((Theta_deriv (D.tau1 x)).comp x htau).const_mul (D.sd D.L)
    apply h.congr_deriv
    field_simp [ne_of_gt hsL] <;> ring
  · have htau : Tendsto (fun x : ℝ => -D.tau1 x) atTop atTop := by
      have h : Tendsto (fun x : ℝ => (x + -(D.xstar + D.mean D.L)) / D.sd D.L)
          atTop atTop :=
        (tendsto_atTop_add_const_right atTop (-(D.xstar + D.mean D.L)) tendsto_id).atTop_div_const hsL
      simpa only [Data.tau1, neg_div, neg_neg, sub_eq_add_neg] using h
    have h := (iota_theta_negative_limit.comp htau).const_mul (D.sd D.L)
    change Tendsto (fun x : ℝ => D.sd D.L * Theta (D.tau1 x)) atTop (𝓝 0)
    simpa only [Function.comp_apply, neg_neg, mul_zero] using h

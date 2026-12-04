-- Prove2me | solution 1 for betaPrimePowerKernelLIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:01:08.876245+00:00
-- url     : https://prove2.me/submissions/7768e462-c03e-4475-9f3d-22072649da2a

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem gammaLIntegralAtPositiveRateV1 (p r : ℝ) (hp : 0 < p) (hr : 0 < r) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t^(p-1)*Real.exp (-(r*t))) ∂volume) =
      ENNReal.ofReal (r^(-p)*Real.Gamma p) := by
  have hi : IntegrableOn (fun t : ℝ => t^(p-1)*Real.exp (-(r*t))) (Ioi 0) volume := by
    by_contra h
    have hI := Real.integral_rpow_mul_exp_neg_mul_Ioi hp hr
    rw [integral_undef h] at hI
    exact (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hr) _) (Real.Gamma_pos_of_pos hp)).ne' hI.symm
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun t : ℝ => t^(p-1)*Real.exp (-(r*t)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (a := p) hp hr,
    one_div,Real.inv_rpow hr.le,← Real.rpow_neg hr.le]

theorem solution (a b y : ℝ) (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) :
    (∫⁻ s : ℝ in Ioi 0, ENNReal.ofReal (s^(b-1) / (s+y)^(a+b)) ∂volume) =
      ENNReal.ofReal ((y^(-a)*Real.Gamma a*Real.Gamma b)/Real.Gamma (a+b)) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let j (p : ℝ × ℝ) :=
    ENNReal.ofReal (p.1^(b-1) * p.2^(a+b-1) * Real.exp (-((p.1+y)*p.2)))
  let w (s : ℝ) := ENNReal.ofReal (s^(b-1) / (s+y)^(a+b))
  let q (t : ℝ) := ENNReal.ofReal (t^(a-1) * Real.exp (-(y*t)))
  have hj : Measurable j := by dsimp [j]; fun_prop
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hq : Measurable q := by dsimp [q]; fun_prop
  have hG : 0 < Real.Gamma (a+b) := Real.Gamma_pos_of_pos (add_pos ha hb)
  have hGb : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
  have hST : ∀ᵐ s ∂μ, (∫⁻ t, j (s,t) ∂μ) = ENNReal.ofReal (Real.Gamma (a+b)) * w s := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    have hsn : 0 < s := hs
    let B (t : ℝ) := ENNReal.ofReal (t^(a+b-1) * Real.exp (-((s+y)*t)))
    have hm : Measurable B := by dsimp [B]; fun_prop
    have hf (t : ℝ) : j (s,t) = ENNReal.ofReal (s^(b-1)) * B t := by
      dsimp [j,B]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hsn.le _),mul_assoc]
    simp_rw [hf]
    rw [lintegral_const_mul _ hm]
    change ENNReal.ofReal (s^(b-1)) * (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal
      (t^(a+b-1)*Real.exp (-((s+y)*t))) ∂volume) = _
    rw [gammaLIntegralAtPositiveRateV1 (a+b) (s+y) (add_pos ha hb) (add_pos hsn hy)]
    unfold w
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hsn.le _), ← ENNReal.ofReal_mul hG.le,
      Real.rpow_neg (add_pos hsn hy).le,div_eq_mul_inv]
    congr 1
    ring
  have hTS : ∀ᵐ t ∂μ, (∫⁻ s, j (s,t) ∂μ) = ENNReal.ofReal (Real.Gamma b) * q t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    let B (s : ℝ) := ENNReal.ofReal (s^(b-1) * Real.exp (-(t*s)))
    let C := t^(a+b-1)*Real.exp (-(y*t))
    have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_nonneg _)
    have hm : Measurable B := by dsimp [B]; fun_prop
    have hf (s : ℝ) : j (s,t) = ENNReal.ofReal C * B s := by
      dsimp [j,B,C]
      rw [← ENNReal.ofReal_mul hC,show -((s+y)*t) = -(y*t)+(-(t*s)) by ring,Real.exp_add]
      congr 1
      ring
    simp_rw [hf]
    rw [lintegral_const_mul _ hm]
    change ENNReal.ofReal C * (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal
      (s^(b-1)*Real.exp (-(t*s))) ∂volume) = _
    rw [gammaLIntegralAtPositiveRateV1 b t hb ht0,← ENNReal.ofReal_mul hC]
    unfold q
    rw [← ENNReal.ofReal_mul hGb.le]
    congr 1
    calc
      C*(t^(-b)*Real.Gamma b) =
          (t^(a+b-1)*t^(-b))*Real.exp (-(y*t))*Real.Gamma b := by dsimp [C]; ring
      _ = _ := by rw [← Real.rpow_add ht0,show a+b-1+(-b) = a-1 by ring]; ring
  have hEq : ENNReal.ofReal (Real.Gamma (a+b)) * (∫⁻ s, w s ∂μ) =
      ENNReal.ofReal (Real.Gamma b) * (∫⁻ t, q t ∂μ) := by
    rw [← lintegral_const_mul _ hw,← lintegral_const_mul _ hq]
    exact (lintegral_congr_ae hST).symm.trans
      ((lintegral_lintegral_swap hj.aemeasurable).trans (lintegral_congr_ae hTS))
  change ENNReal.ofReal (Real.Gamma (a+b)) * (∫⁻ s in Ioi (0:ℝ), w s ∂volume) =
      ENNReal.ofReal (Real.Gamma b) *
        (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^(a-1)*Real.exp (-(y*t))) ∂volume) at hEq
  rw [gammaLIntegralAtPositiveRateV1 a y ha hy,← ENNReal.ofReal_mul hGb.le] at hEq
  change (∫⁻ s in Ioi (0:ℝ), w s ∂volume) = _
  apply (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr hG).ne' ENNReal.ofReal_ne_top).mp
  conv_lhs => rw [mul_comm, hEq]
  conv_rhs => rw [mul_comm,← ENNReal.ofReal_mul hG.le]
  congr 1
  field_simp [hG.ne'] <;> ring

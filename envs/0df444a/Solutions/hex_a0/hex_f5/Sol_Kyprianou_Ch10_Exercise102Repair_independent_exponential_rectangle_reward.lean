-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.independent_exponential_rectangle_reward
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T01:17:54.187483+00:00
-- url     : https://prove2.me/submissions/1da7a056-ea4b-4914-86ca-6440ff8cd3dc

import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M D : Ω → ℝ)
    (hM : Measurable M) (hD : Measurable D) (hI : IndepFun M D P)
    (l : ℝ) (hl : 0 < l) (hLaw : P.map M = expMeasure l)
    (x : ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ w, {w | M w < x}.indicator (fun w => g (x+D w-M w)) w ∂P) =
      ∫⁻ b in Ioc (0 : ℝ) x, (ENNReal.ofReal l * ENNReal.ofReal (Real.exp (-(l*b)))) *
        (∫⁻ d, g (x+d-b) ∂P.map D) ∂volume := by
  let L : ℝ × ℝ → ℝ≥0∞ :=
    {p : ℝ × ℝ | p.1 < x}.indicator (fun p => g (x+p.2-p.1))
  have hL : Measurable L := (hg.comp ((measurable_const.add measurable_snd).sub measurable_fst)).indicator
    (measurableSet_lt measurable_fst measurable_const)
  letI : IsProbabilityMeasure (P.map D) := Measure.isProbabilityMeasure_map hD.aemeasurable
  letI : IsProbabilityMeasure (expMeasure l) := isProbabilityMeasure_expMeasure hl
  have H := hI.map_prod_eq_prod_map_map hM.aemeasurable hD.aemeasurable
  rw [hLaw] at H
  have hE : (∫⁻ p, L p ∂(expMeasure l).prod (P.map D)) =
      ∫⁻ w, {w | M w < x}.indicator (fun w => g (x+D w-M w)) w ∂P := by
    rw [← H,lintegral_map hL (hM.prodMk hD)]
    rfl
  rw [← hE,lintegral_prod _ hL.aemeasurable]
  change (∫⁻ b, (∫⁻ d, L (b,d) ∂P.map D) ∂volume.withDensity (exponentialPDF l)) = _
  have hK : Measurable (fun b => ∫⁻ d, L (b,d) ∂P.map D) :=
    Measurable.lintegral_prod_right (f := fun b d => L (b,d)) hL
  have hPDF : Measurable (exponentialPDF l) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal l)
  rw [lintegral_withDensity_eq_lintegral_mul _ hPDF hK, ← lintegral_indicator measurableSet_Ioc]
  apply lintegral_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne 0,(volume : Measure ℝ).ae_ne x] with b hb0 hbx
  simp only [Pi.mul_apply]
  by_cases h0 : 0 ≤ b
  · rw [exponentialPDF_of_nonneg h0, ENNReal.ofReal_mul hl.le]
    by_cases h : b < x
    · have hJ : b ∈ Ioc (0 : ℝ) x := ⟨lt_of_le_of_ne h0 (Ne.symm hb0),h.le⟩
      rw [indicator_of_mem hJ]
      congr 1
      apply lintegral_congr
      intro d
      exact indicator_of_mem (show (b,d) ∈ {p : ℝ × ℝ | p.1 < x} from h) _
    · have hJ : b ∉ Ioc (0 : ℝ) x := fun hb => h ((lt_of_le_of_ne hb.2 hbx))
      rw [indicator_of_notMem hJ]
      have hZero : (fun d : ℝ => L (b,d)) = fun _ => 0 := by
        funext d
        exact indicator_of_notMem (show (b,d) ∉ {p : ℝ × ℝ | p.1 < x} from h) _
      rw [hZero,lintegral_zero,mul_zero]
  · have hJ : b ∉ Ioc (0 : ℝ) x := fun hb => h0 hb.1.le
    rw [indicator_of_notMem hJ,exponentialPDF_of_neg (not_le.mp h0),zero_mul]

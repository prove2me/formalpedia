-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.scale_second_primitive_jump_fubini
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:18:59.839377+00:00
-- url     : https://prove2.me/submissions/5dc23062-1cd9-4299-a8c0-bc8b744bdfc7

import Theorems.hex_ed.hex_0f.Thm_LoeffenRenaud2010_Bridges_scale_primitive_compensated_kernel_integral
import Theorems.hex_59.hex_30.Thm_LoeffenRenaud2010_Bridges_monotone_primitive_compensated_sign
import Theorems.hex_5e.hex_62.Thm_LoeffenRenaud2010_Bridges_fubini_fixed_sign_kernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (ν : Measure ℝ) [SFinite (ν.restrict (Iio (0 : ℝ)))]
    (W : ℝ → ℝ) (hWm : Monotone W) (hW0 : ∀ x, 0 ≤ W x)
    (hNeg : ∀ x < 0, W x = 0) (hWi : ∀ a b, IntervalIntegrable W volume a b)
    (x : ℝ) (hx : 0 ≤ x) :
    let I := fun z => ∫ t in (0 : ℝ)..z, W t
    let J := fun z => ∫ t in (0 : ℝ)..z, I t
    let c := (Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ))
    IntegrableOn (fun y => J (x+y)-J x-(y*c y)*I x) (Iio 0) ν →
    (∫ t in (0 : ℝ)..x, (∫ y in Iio (0 : ℝ), I (t+y)-I t-(y*c y)*W t ∂ν)) =
      ∫ y in Iio (0 : ℝ), J (x+y)-J x-(y*c y)*I x ∂ν := by
  let I := fun z => ∫ t in (0 : ℝ)..z, W t
  let J := fun z => ∫ t in (0 : ℝ)..z, I t
  let c := (Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ))
  let μ := (volume : Measure ℝ).restrict (Ioc 0 x)
  let νr := ν.restrict (Iio 0)
  let K := fun t y => I (t+y)-I t-(y*c y)*W t
  let H := fun y => J (x+y)-J x-(y*c y)*I x
  have hI : Continuous I := intervalIntegral.continuous_primitive hWi 0
  have hc : Measurable c := measurable_const.indicator measurableSet_Ioo
  have hMeas : Measurable (Function.uncurry K) :=
    ((hI.measurable.comp (measurable_fst.add measurable_snd)).sub (hI.measurable.comp measurable_fst)).sub
      ((measurable_snd.mul (hc.comp measurable_snd)).mul (hWm.measurable.comp measurable_fst))
  change Integrable H νr → _
  intro hHI
  have hSlice : ∀ᵐ y ∂νr, Integrable (fun t => K t y) μ ∧
      ((∀ᵐ t ∂μ, 0 ≤ K t y) ∨ ∀ᵐ t ∂μ, K t y ≤ 0) ∧ (∫ t, K t y ∂μ) = H y := by
    filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Iio (a := (0 : ℝ)))] with y hy
    have Hc : Continuous (fun t => I (t+y)-I t) := (hI.comp (continuous_id.add continuous_const)).sub hI
    have hKI : IntervalIntegrable (fun t => K t y) volume 0 x :=
      (Hc.intervalIntegrable _ _).sub ((hWi 0 x).const_mul (y*c y))
    refine ⟨hKI.1,?_,?_⟩
    · by_cases h : y ≤ -1
      · right
        exact Eventually.of_forall (fun t => by
          have HH := (LoeffenRenaud2010.Bridges.monotone_primitive_compensated_sign W hWi hW0 hWm t y hy).1 h
          simpa only [K,c,mul_assoc,mul_left_comm,mul_comm,I] using HH)
      · left
        exact Eventually.of_forall (fun t => by
          have HH := (LoeffenRenaud2010.Bridges.monotone_primitive_compensated_sign W hWi hW0 hWm t y hy).2 (lt_of_not_ge h)
          simpa only [K,c,mul_assoc,mul_left_comm,mul_comm,I] using HH)
    · have hEq := LoeffenRenaud2010.Bridges.scale_primitive_compensated_kernel_integral W hWi hNeg x y (y*c y) (mem_Iio.mp hy).le
      change (∫ t in (0 : ℝ)..x, K t y) = H y at hEq
      rw [intervalIntegral.integral_of_le hx] at hEq
      exact hEq
  have hF := (LoeffenRenaud2010.Bridges.fubini_fixed_sign_kernel μ νr K H hMeas.aestronglyMeasurable hHI hSlice).2
  rw [intervalIntegral.integral_of_le hx]
  exact hF

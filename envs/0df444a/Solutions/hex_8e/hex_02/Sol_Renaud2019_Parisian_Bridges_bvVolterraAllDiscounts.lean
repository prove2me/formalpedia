-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.bvVolterraAllDiscounts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:53:16.050838+00:00
-- url     : https://prove2.me/submissions/4a728031-7360-4209-b557-601ff873a4f8

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_83.hex_04.Thm_Renaud2019_Parisian_Bridges_bvWeightedGap
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Theorems.hex_da.hex_42.Thm_AvramDividend_Classical_scaleFunction_shiftedLaplace_integrable
import Theorems.hex_bd.hex_4a.Thm_AvramDividend_Classical_scaleFunction_shifted_laplace_transform
import Theorems.hex_9f.hex_40.Thm_AvramDividend_Classical_positive_laplace_interval_primitive_real
import Theorems.hex_f8.hex_9e.Thm_AvramDividend_Classical_positive_laplace_constant_reference
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic intervalIntegral
open scoped NNReal ENNReal Interval Topology
noncomputable section
set_option autoImplicit false

/-- The nonnegative-gap Volterra equation for general BV scales. The jump gap
is integrated as a nonnegative difference, so atoms and infinite activity
pose no change to the statement. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hLarge : ∃ t : ℝ, 0 ≤ t ∧ ∀ s ≥ t, q < L.ψ s) (W : ℝ → ℝ)
    (hW : IsScaleFunction L q W) (hBV : L.BoundedVariation) :
    let J (x : ℝ) := q*W x+(∫ y in Iio (0 : ℝ), W x-W (x+y) ∂L.ν)
    (∀ x > 0, IntervalIntegrable J volume 0 x) ∧
    ∀ x > 0, L.drift*W x = 1+∫ z in (0 : ℝ)..x, J z := by
  let d := L.drift
  let J (x : ℝ) := ∫ y in Iio (0 : ℝ), W x-W (x+y) ∂L.ν
  let F (x : ℝ) := q*W x+J x
  let G (x : ℝ) := 1+∫ z in (0 : ℝ)..x, F z
  have hd : 0 < d := lt_of_not_ge (fun h => hL.1 ⟨hBV,Or.inl h⟩)
  obtain ⟨β,hβ,hβq⟩ := hLarge
  let b := max (1 : ℝ) β
  have hb : 1 ≤ b := le_max_left _ _
  have hLap (t : ℝ) (ht : b ≤ t) :
      IntegrableOn (fun x : ℝ => Real.exp (-(t*x))*F x) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-(t*x))*F x) =
        (q+(d*t-L.ψ t))*(L.ψ t-q)⁻¹ := by
    have ht1 := hb.trans ht
    have ht0 : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 1).trans ht1
    have hqt := hβq t ((le_max_right _ _).trans ht)
    obtain ⟨hJI,hJ⟩ := Renaud2019.Parisian.Bridges.bvWeightedGap L q W hW hBV t ht1 hqt
    have hWI : IntegrableOn (fun x : ℝ => Real.exp (-(t*x))*W x) (Ioi 0) := by
      simpa only [add_zero] using scaleFunction_shiftedLaplace_integrable L q W hW t 0 ht0 hqt le_rfl
    have hWTF : (∫ x in Ioi (0 : ℝ), Real.exp (-(t*x))*W x) = (L.ψ t-q)⁻¹ := by
      simpa using scaleFunction_shifted_laplace_transform L q W hW t 0 ht0 hqt le_rfl
    have hRw : (fun x : ℝ => Real.exp (-(t*x))*F x) =
        (fun x : ℝ => q*(Real.exp (-(t*x))*W x)+Real.exp (-(t*x))*J x) := by
      funext x; dsimp [F]; ring
    rw [hRw]
    refine ⟨(hWI.const_mul q).add hJI, ?_⟩
    rw [MeasureTheory.integral_add (hWI.const_mul q) hJI,
      MeasureTheory.integral_const_mul, hWTF, hJ]
    ring
  have hFL (x : ℝ) (hx : 0 < x) : IntervalIntegrable F volume 0 x := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).2
    have H := (hLap b le_rfl).1.mono_set (show Ioc (0 : ℝ) x ⊆ Ioi 0 from Ioc_subset_Ioi_self)
    have hMeas : AEStronglyMeasurable F (volume.restrict (Ioc (0 : ℝ) x)) := by
      rw [show F = (fun y => Real.exp (b*y) * (Real.exp (-(b*y)) * F y)) from by
        funext y
        rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] ]
      exact (by fun_prop : Continuous (fun y : ℝ => Real.exp (b*y))).aestronglyMeasurable.mul H.aestronglyMeasurable
    refine (H.const_mul (Real.exp (b*x))).mono hMeas ?_
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=x))] with y hy
    change ‖F y‖ ≤ ‖Real.exp (b*x)*(Real.exp (-(b*y))*F y)‖
    have he : F y = Real.exp (b*y)*(Real.exp (-(b*y))*F y) := by
      rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    calc
      ‖F y‖ = Real.exp (b*y)*‖Real.exp (-(b*y))*F y‖ := by
        nth_rw 1 [he]
        rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      _ ≤ Real.exp (b*x)*‖Real.exp (-(b*y))*F y‖ :=
        mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2 ((by norm_num : (0 : ℝ) ≤ 1).trans hb)))
          (norm_nonneg _)
      _ = _ := by simp only [norm_mul,Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hGcont : ContinuousOn G (Ioi 0) := by
    apply ContinuousOn.const_add
    intro x hx
    have hx' : 0 < x := hx
    have hxp : 0 ≤ x+1 := by linarith
    have hp := continuousOn_primitive_interval' (hFL (x+1) (by linarith))
      (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 (x+1))
    rw [uIcc_of_le hxp] at hp
    have hmem : x ∈ Icc (0 : ℝ) (x+1) := ⟨hx'.le,by linarith⟩
    exact ((hp x hmem).continuousAt (Icc_mem_nhds hx' (by linarith))).continuousWithinAt
  refine ⟨hFL, ?_⟩
  apply continuousOn_Ioi_eq_of_laplace_eq_signed (fun x => d*W x) G b
    (continuousOn_const.mul (hW.2.2.1.mono Ioi_subset_Ici_self)) hGcont
  intro t ht
  have ht1 := hb.trans ht.le
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hqt := hβq t ((le_max_right _ _).trans ht.le)
  have he : IntegrableOn (fun x : ℝ => Real.exp (-(t*x))*F x) (Ioi 0) :=
    by simpa only [neg_mul] using (hLap t ht.le).1
  obtain ⟨hPI,hP⟩ := positive_laplace_interval_primitive_real F t ht0 he
  obtain ⟨hCI,hC⟩ := positive_laplace_constant_reference t ht0
  have hWI : IntegrableOn (fun x : ℝ => Real.exp (-(t*x))*W x) (Ioi 0) := by
    simpa only [neg_mul,add_zero] using scaleFunction_shiftedLaplace_integrable L q W hW t 0 ht0.le hqt le_rfl
  have hT : (∫ x in Ioi (0 : ℝ), Real.exp (-(t*x))*W x) = (L.ψ t-q)⁻¹ := by
    simpa only [neg_mul,add_zero,mul_zero,Real.exp_zero,one_mul] using
      scaleFunction_shifted_laplace_transform L q W hW t 0 ht0.le hqt le_rfl
  have hg (x : ℝ) : Real.exp (-(t*x))*G x = Real.exp (-(t*x))+Real.exp (-(t*x))*(∫ z in (0 : ℝ)..x, F z) := by
    dsimp [G]; ring
  have hf (x : ℝ) : Real.exp (-(t*x))*(d*W x) = d*(Real.exp (-(t*x))*W x) := by ring
  simp_rw [neg_mul,hg,hf]
  refine ⟨hWI.const_mul d,hCI.add hPI,?_⟩
  rw [MeasureTheory.integral_const_mul,MeasureTheory.integral_add hCI hPI,hP,hC,hT]
  rw [show (∫ x in Ioi (0 : ℝ), Real.exp (-(t*x))*F x) =
    (q+(d*t-L.ψ t))*(L.ψ t-q)⁻¹ from by simpa only [neg_mul] using (hLap t ht.le).2]
  field_simp [ht0.ne', sub_ne_zero.mpr hqt.ne']
  <;> ring

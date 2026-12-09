-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.bvWeightedGap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:51:32.632969+00:00
-- url     : https://prove2.me/submissions/c59cdba1-fbf3-4d7b-8709-ca720a56f1b7

import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_da.hex_42.Thm_AvramDividend_Classical_scaleFunction_shiftedLaplace_integrable
import Theorems.hex_bd.hex_4a.Thm_AvramDividend_Classical_scaleFunction_shifted_laplace_transform
import Theorems.hex_95.hex_2c.Thm_AvramDividend_Classical_bv_exponent_negative_jump_deficit_exact
import Theorems.hex_fe.hex_d1.Thm_AvramDividend_Classical_chat07_bv_negative_jump_min_abs_integrable
import Theorems.hex_a9.hex_27.Thm_AvramDividend_Classical_levy_negative_jump_measure_sFinite
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- Laplace transform of the nonnegative jump gap in the bounded-variation
renewal equation. Cancellation is done per jump before integrating over the
possibly infinite Lévy measure. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction L q W) (hBV : L.BoundedVariation)
    (θ : ℝ) (hθ : 1 ≤ θ) (hθq : q < L.ψ θ) :
    let J (x : ℝ) := ∫ y in Iio (0 : ℝ), W x-W (x+y) ∂L.ν
    IntegrableOn (fun x : ℝ => Real.exp (-(θ*x))*J x) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*J x) =
      (L.drift*θ-L.ψ θ)*(L.ψ θ-q)⁻¹ := by
  let J (x : ℝ) := ∫ y in Iio (0 : ℝ), W x-W (x+y) ∂L.ν
  let u := L.ν.restrict (Iio (0 : ℝ))
  let v : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F (z : ℝ×ℝ) := Real.exp (-(θ*z.2))*(W z.2-W (z.2+z.1))
  let G (y : ℝ) := 1-Real.exp (θ*y)
  let c := (L.ψ θ-q)⁻¹
  have hθ0 : 0 ≤ θ := by linarith
  letI : SFinite u := levy_negative_jump_measure_sFinite L
  have hmon : Monotone W := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · exact hW.2.2.2.1 ha (ha.trans hab) hab
    · rw [hW.1 a (lt_of_not_ge ha)]
      by_cases hb : 0 ≤ b
      · exact hW.2.1 b hb
      · rw [hW.1 b (lt_of_not_ge hb)]
  have hME : Measurable (fun z : ℝ × ℝ => Real.exp (-(θ*z.2))) := by fun_prop
  have hM : Measurable F := hME.mul ((hmon.measurable.comp measurable_snd).sub
      (hmon.measurable.comp (measurable_snd.add measurable_fst)))
  have hJ (y : ℝ) (hy : y < 0) : Integrable (fun x => F (y,x)) v := by
    have H := (scaleFunction_shiftedLaplace_integrable L q W hW θ 0 hθ0 hθq le_rfl).sub
      (scaleFunction_shiftedLaplace_integrable L q W hW θ y hθ0 hθq hy.le)
    change Integrable (fun x => F (y,x)) (volume.restrict (Ioi 0))
    have heq : (fun x => F (y,x)) =
        (fun x => Real.exp (-(θ*x))*W (x+0))-(fun x => Real.exp (-(θ*x))*W (x+y)) := by
      funext x
      simp only [F,Pi.sub_apply,add_zero,mul_sub]
    rw [heq]
    exact H
  have hNorm (y : ℝ) (hy : y < 0) : (∫ x, ‖F (y,x)‖ ∂v) = G y*c := by
    have hW0 := scaleFunction_shiftedLaplace_integrable L q W hW θ 0 hθ0 hθq le_rfl
    have hWy := scaleFunction_shiftedLaplace_integrable L q W hW θ y hθ0 hθq hy.le
    change (∫ x, ‖F (y,x)‖ ∂v) = _
    rw [show (fun x => ‖F (y,x)‖) = fun x => F (y,x) from by
      funext x
      rw [Real.norm_eq_abs,abs_of_nonneg]
      exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (hmon (by linarith)))]
    simp only [F,mul_sub]
    have hW0' : IntegrableOn (fun x : ℝ => Real.exp (-(θ*x))*W x) (Ioi 0) :=
      by simpa only [add_zero] using hW0
    rw [integral_sub (show Integrable _ v from hW0') (show Integrable _ v from hWy),
      show (fun x : ℝ => Real.exp (-(θ*x))*W x) =
        (fun x : ℝ => Real.exp (-(θ*x))*W (x+0)) from by simp only [add_zero],
      scaleFunction_shifted_laplace_transform L q W hW θ 0 hθ0 hθq le_rfl,
      scaleFunction_shifted_laplace_transform L q W hW θ y hθ0 hθq hy.le]
    dsimp [G,c]
    simp [sub_mul]
  have hA (y : ℝ) (hy : y < 0) : 0 ≤ G y :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ0 hy.le))
  have hGap : Integrable G u := by
    have hI := (chat07_bv_negative_jump_min_abs_integrable L hBV).const_mul θ
    refine hI.mono' (by dsimp [G]; fun_prop) ?_
    filter_upwards [ae_restrict_mem (μ:=L.ν) measurableSet_Iio] with y hy
    have hy' : y < 0 := hy
    rw [Real.norm_eq_abs,abs_of_nonneg (hA y hy')]
    change G y ≤ θ*min 1 |y|
    rcases le_total |y| 1 with hm | hm
    · rw [min_eq_right hm,abs_of_neg hy']
      have he := Real.add_one_le_exp (θ*y)
      dsimp [G]
      nlinarith
    · rw [min_eq_left hm,mul_one]
      exact (sub_le_self 1 (Real.exp_nonneg _)).trans hθ
  have hFP : Integrable F (u.prod v) := by
    apply (integrable_prod_iff hM.aestronglyMeasurable).2
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (μ:=L.ν) measurableSet_Iio] with y hy
      exact hJ y hy
    · apply (hGap.mul_const c).congr
      filter_upwards [ae_restrict_mem (μ:=L.ν) measurableSet_Iio] with y hy
      exact (hNorm y hy).symm
  have hSwap := hFP.swap
  have hIn : Integrable (fun x => ∫ y, F (y,x) ∂u) v := hSwap.integral_prod_left
  have hEval (x : ℝ) : (∫ y, F (y,x) ∂u) = Real.exp (-(θ*x))*J x := by
    dsimp only [F,J,u]
    exact integral_const_mul _ _
  change Integrable (fun x => Real.exp (-(θ*x))*J x) v ∧ _
  refine ⟨hIn.congr (ae_of_all _ hEval), ?_⟩
  change (∫ x, Real.exp (-(θ*x))*J x ∂v) = _
  simp_rw [←hEval]
  rw [integral_integral_swap (f := fun x y => F (y,x)) hSwap]
  have hIInner : (fun y => ∫ x, F (y,x) ∂v) =ᵐ[u] fun y => G y*c := by
    filter_upwards [ae_restrict_mem (μ:=L.ν) measurableSet_Iio] with y hy
    have hy' : y < 0 := hy
    rw [← hNorm y hy']
    congr 1
    funext x
    rw [Real.norm_eq_abs,abs_of_nonneg]
    exact mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (hmon (by linarith)))
  rw [integral_congr_ae hIInner,integral_mul_const]
  exact congrArg (· * c) (bv_exponent_negative_jump_deficit_exact L hBV θ hθ).symm

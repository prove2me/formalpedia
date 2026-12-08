-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_uniform_generator_envelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:23:12.436175+00:00
-- url     : https://prove2.me/submissions/c46c94cc-6ce3-416b-960d-5af5c8811359

import Theorems.hex_03.hex_06.Thm_LoeffenRenaud2010_Bridges_uniform_secant_error_of_lipschitz_derivative
import Theorems.hex_23.hex_cd.Thm_LoeffenRenaud2010_Bridges_finite_mean_far_negative_jump_envelope
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (hν : ∫⁻ y, ENNReal.ofReal (min 1 (y^2)) ∂ν < ⊤)
    (hm : LoeffenRenaud2010.finiteMean ν) (v : ℝ → ℝ)
    (hC : ContDiffOn ℝ 1 v (Ioi 0))
    (hL : LoeffenRenaud2010.LocallyLipschitzDerivative v)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hGrow : ∀ t ≤ b, |v t| ≤ A+B*|t|) :
    ∃ E : ℝ → ℝ, IntegrableOn E (Iio (0 : ℝ)) ν ∧
      ∀ x ∈ Icc a b, ∀ y < 0, ‖SpectrallyNegativeLevy.generatorIntegrand v x y‖ ≤ E y := by
  let d := min (a/2) (1/2)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hd1 : d ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have had : 0 < a-d := by
    have H : d ≤ a/2 := min_le_left _ _
    linarith
  have haLE : a-d ≤ a := sub_le_self _ hd.le
  let J := SpectrallyNegativeLevy.generatorIntegrand v
  obtain ⟨C,hC0,hCL⟩ := hL (a-d) b had (haLE.trans hab)
  have hsub : Icc (a-d) b ⊆ Ioi 0 := fun _ h => had.trans_le h.1
  let D := A+A+B*(|a|+|b|)+B*(|a|+|b|)
  let F := B+|deriv v a|+C*(|a|+|a|+|b|)
  have hNear (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Ioo (-d) 0) : ‖J x y‖ ≤ C*y^2 := by
    have hh : x+y ∈ Icc (a-d) b := ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩
    have hsec := LoeffenRenaud2010.Bridges.uniform_secant_error_of_lipschitz_derivative v (a-d) b C hC0
      (hC.continuousOn.mono hsub)
      (fun z hz => (hC.differentiableOn (by norm_num) z (had.trans hz.1)).differentiableAt
        (Ioi_mem_nhds (had.trans hz.1))) hCL x (x+y) ⟨haLE.trans hx.1,hx.2⟩ hh (by linarith [hy.2])
    have htr : y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.1], hy.2.trans zero_lt_one⟩
    have H : J x y = y*(slope v x (x+y)-deriv v x) := by
      dsimp [J,SpectrallyNegativeLevy.generatorIntegrand]
      simp only [indicator_of_mem htr,Pi.one_apply,mul_one,slope_def_field,show x+y-x = y by ring]
      field_simp [hy.2.ne] <;> ring
    rw [Real.norm_eq_abs,H,abs_mul,show y^2 = |y| * |y| by rw [← abs_mul,← pow_two,abs_of_nonneg (sq_nonneg _)]]
    rw [show x+y-x=y by ring] at hsec
    exact (mul_le_mul_of_nonneg_left hsec (abs_nonneg _)).trans_eq (by ring)
  have hBnear : IntegrableOn (fun y : ℝ => C*y^2) (Ioo (-d) 0) ν := by
    have hm' : Integrable (fun y : ℝ => min 1 (y^2)) ν :=
      (lintegral_ofReal_ne_top_iff_integrable
        ((measurable_const.min (measurable_id.pow_const (2 : ℕ)) (α := ℝ)).aestronglyMeasurable)
        (Eventually.of_forall (fun _ => le_min zero_le_one (sq_nonneg _)))).1 hν.ne
    refine ((hm'.const_mul C).integrableOn (s := Ioo (-d) 0)).congr_fun ?_ measurableSet_Ioo
    intro y hy
    change C*min 1 (y^2) = C*y^2
    have hy1 : -1 < y := by linarith [hy.1]
    rw [min_eq_right ((sq_lt_one_iff_abs_lt_one y).mpr (abs_lt.mpr ⟨hy1,hy.2.trans zero_lt_one⟩)).le]
  obtain ⟨hFin,hFar⟩ := LoeffenRenaud2010.Bridges.finite_mean_far_negative_jump_envelope
    ν d hd hd1 hν hm
  have hBfar : IntegrableOn (fun y : ℝ => D+F*|y|) (Iic (-d)) ν :=
    (integrableOn_const (C := D) hFin.ne).add (hFar.const_mul F)
  have hFarBound (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Iic (-d)) :
      ‖J x y‖ ≤ D+F*|y| := by
    have hx0 : 0 ≤ x := ha.le.trans hx.1
    have hb0 : 0 ≤ b := hx0.trans hx.2
    have hax : |x| ≤ |a|+|b| := by
      rw [abs_of_nonneg hx0,abs_of_nonneg hb0]
      linarith [hx.2,abs_nonneg a]
    have hxd : |deriv v x| ≤ |deriv v a|+C*(|a|+|a|+|b|) := by
      have hh := hCL a ⟨haLE,hab⟩ x ⟨haLE.trans hx.1,hx.2⟩
      have hAX : |a-x| ≤ |a|+|a|+|b| := by linarith [abs_sub a x]
      have htri := abs_sub (deriv v x) (deriv v a)
      have H' := abs_add_le (deriv v x-deriv v a) (deriv v a)
      rw [sub_add_cancel,abs_sub_comm] at H'
      linarith [hh.trans (mul_le_mul_of_nonneg_left hAX hC0)]
    have hy0 : y ≤ 0 := (mem_Iic.mp hy).trans (neg_nonpos.mpr hd.le)
    have h1 := (hGrow (x+y) ((add_le_of_nonpos_right hy0).trans hx.2)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (abs_add_le x y) hB) A)
    have hInd : |(Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
      by_cases hh : y ∈ Ioo (-1 : ℝ) 1 <;> simp [hh]
    have h2 : |deriv v x*y*(Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) y| ≤ |deriv v x| * |y| := by
      rw [abs_mul,abs_mul]
      exact (mul_le_mul_of_nonneg_left hInd (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (mul_one _)
    change |v (x+y)-v x-deriv v x*y*(Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) y| ≤ _
    let z := deriv v x*y*(Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) y
    have H := (abs_sub (v (x+y)-v x) z).trans (add_le_add (abs_sub _ _) h2)
    have hxb := mul_le_mul_of_nonneg_left hax hB
    have hxdy := mul_le_mul_of_nonneg_right hxd (abs_nonneg y)
    dsimp [D,F]
    linarith [hGrow x hx.2]
  let E := fun y : ℝ => if y ≤ -d then D+F*|y| else C*y^2
  have hSplit : Iic (-d) ∪ Ioo (-d) 0 = Iio 0 := by
    ext y
    simp only [mem_union,mem_Iic,mem_Ioo,mem_Iio]
    exact ⟨fun h => h.elim (fun h => h.trans_lt (neg_neg_of_pos hd)) And.right,
      fun h => (le_or_gt y (-d)).elim Or.inl (fun h' => Or.inr ⟨h',h⟩)⟩
  refine ⟨E,?_ ,?_⟩
  · rw [← hSplit]
    exact (hBfar.congr_fun (fun y hy => by simp [E,mem_Iic.mp hy]) measurableSet_Iic).union
      (hBnear.congr_fun (fun y hy => by simp [E,not_le_of_gt hy.1]) measurableSet_Ioo)
  · intro x hx y hy
    by_cases h : y ≤ -d
    · simpa [E,h] using hFarBound x hx y h
    · simpa [E,h] using hNear x hx y ⟨not_le.mp h,hy⟩

-- Prove2me | solution 1 for KLP2012.Bridges.spectralMixedMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:13:20.604081+00:00
-- url     : https://prove2.me/submissions/0a7d6506-1666-42a4-9abf-925c5d7edfec

import Mathlib
import Theorems.hex_17.hex_8e.Thm_Noba2018_Periodic_laplaceMixtureDerivative
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ] (w : ℝ → ℝ)
    (hw : Measurable w) (b : ℝ) (hI : IntegrableOn w (Ioo (0:ℝ) b))
    (n : ℕ) (x : ℝ) (hx : b<x) :
    let J (t : ℝ) := ∫ y in Ioo (0:ℝ) b, Real.exp (y*t)*w y
    IntegrableOn (fun t=>t^n*Real.exp (-x*t)*J t) (Ioi (0:ℝ)) μ ∧
    (∫ y in Ioo (0:ℝ) b,w y*(∫ t in Ioi (0:ℝ), t^n*Real.exp (-(x-y)*t) ∂μ)) =
      ∫ t in Ioi (0:ℝ),t^n*Real.exp (-x*t)*J t ∂μ := by
  intro J
  let η := (volume : Measure ℝ).restrict (Ioo 0 b)
  let ν := μ.restrict (Ioi (0:ℝ))
  let G (p : ℝ×ℝ) := w p.1*(p.2^n*Real.exp (-(x-p.1)*p.2))
  let K (t : ℝ) := t^n*Real.exp (-(x-b)*t)
  have hK : Integrable K ν := (Noba2018.Periodic.laplaceMixtureDerivative μ n (x-b) (sub_pos.mpr hx)).2
  have hA : Integrable G (η.prod ν) := by
    have hM : Measurable G := by unfold G; fun_prop
    apply (hI.norm.mul_prod hK.norm).mono' hM.aestronglyMeasurable
    rw [Measure.ae_prod_iff_ae_ae]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo (μ:=(volume : Measure ℝ))] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ:=μ)] with t ht
      change ‖w y*(t^n*Real.exp (-(x-y)*t))‖ ≤ ‖w y‖*‖t^n*Real.exp (-(x-b)*t)‖
      have ht0 : 0≤t := (mem_Ioi.mp ht).le
      rw [norm_mul,Real.norm_eq_abs (t^n*Real.exp (-(x-y)*t)),
        Real.norm_eq_abs (t^n*Real.exp (-(x-b)*t)),
        abs_of_nonneg (by positivity : 0≤t^n*Real.exp (-(x-y)*t)),
        abs_of_nonneg (by positivity : 0≤t^n*Real.exp (-(x-b)*t))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hy.2.le) (mem_Ioi.mp ht).le]))
        (pow_nonneg (mem_Ioi.mp ht).le _)) (norm_nonneg _)
    · exact measurableSet_le hM.norm (by dsimp [K]; fun_prop)
  have hS (t : ℝ) : (∫ y, G (y,t) ∂η) = t^n*Real.exp (-x*t)*J t := by
    have e (y : ℝ) : G (y,t) = (t^n*Real.exp (-x*t))*(Real.exp (y*t)*w y) := by
      dsimp [G]
      have he : Real.exp (-x*t)*Real.exp (y*t)=Real.exp (-(x-y)*t) := by
        rw [←Real.exp_add]; congr 1; ring
      linear_combination (w y*t^n)*(-he)
    simp_rw [e,integral_const_mul]
    rfl
  have hSI : Integrable (fun t => ∫ y, G (y,t) ∂η) ν := hA.swap.integral_prod_left
  have hA' : Integrable (Function.uncurry (fun y t=>G (y,t))) (η.prod ν) := hA
  have hE := integral_integral_swap hA'
  simp_rw [hS] at hSI hE
  refine ⟨hSI,?_⟩
  simpa only [G,integral_const_mul] using hE

-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.slidingInitialTerminalBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:12:11.73119+00:00
-- url     : https://prove2.me/submissions/12f6d6c6-acbf-4fb3-8fe5-3019d32b6717

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter intervalIntegral
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (F : ℝ → ℝ) (hFm : Measurable F) (M F₀ T : ℝ)
    (hT : 0 ≤ T) (hF : ∀ s, 0 ≤ F s ∧ F s ≤ M)
    (hl : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 F₀))
    (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0)) :
    (∀ n, -(∫ v in Ioo (0:ℝ) 1, F (h n*v)) ≤
      (∫ s in (0:ℝ)..T, F (s+h n)-F s)/(h n)) ∧
    Tendsto (fun n => ∫ v in Ioo (0:ℝ) 1, F (h n*v)) atTop (𝓝 F₀) := by
  have hI (a b : ℝ) : IntervalIntegrable F volume a b := by
    rw [intervalIntegrable_iff]
    letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIoc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ,Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    exact Integrable.of_mem_Icc _ _ hFm.aemeasurable (ae_of_all _ hF)
  constructor
  · intro n
    let d := h n
    have hd : 0 < d := hh n
    have hshift : IntervalIntegrable (fun s => F (s+d)) volume 0 T := by
      simpa only [sub_self,add_sub_cancel_right] using (hI d (T+d)).comp_add_right d
    have hbalance : ((∫ s in d..(T+d), F s) - ∫ s in (0:ℝ)..T, F s) =
        ((∫ s in T..(T+d), F s) - ∫ s in (0:ℝ)..d, F s) := by
      linarith [integral_add_adjacent_intervals (hI 0 d) (hI d (T+d)),
        integral_add_adjacent_intervals (hI 0 T) (hI T (T+d))]
    have htr := smul_integral_comp_mul_left (f := F) (a := (0:ℝ)) (b := 1) d
    rw [smul_eq_mul,mul_zero,mul_one,integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at htr
    change -(∫ v in Ioo (0:ℝ) 1,F (d*v)) ≤
      (∫ s in (0:ℝ)..T,F (s+d)-F s)/d
    apply (le_div_iff₀ hd).2
    rw [integral_sub hshift (hI _ _),integral_comp_add_right,zero_add,hbalance,← htr]
    have hn : (0:ℝ) ≤ ∫ s in T..(T+d),F s :=
      intervalIntegral.integral_nonneg (by linarith) (fun s _ => (hF s).1)
    linarith
  · let V := (volume : Measure ℝ).restrict (Ioo (0:ℝ) 1)
    have hV : V univ = 1 := by simp [V,Measure.restrict_apply,Real.volume_Ioo]
    letI : IsFiniteMeasure V := ⟨by rw [hV]; exact ENNReal.one_lt_top⟩
    have he (v : ℝ) (hv : 0 < v) : Tendsto (fun n => F (h n*v)) atTop (𝓝 F₀) := by
      apply hl.comp
      apply tendsto_nhdsWithin_iff.2
      refine ⟨?_,Eventually.of_forall (fun n => mul_pos (hh n) hv)⟩
      simpa using hlim.mul_const v
    have H := tendsto_integral_of_dominated_convergence (μ := V)
      (F := fun n v => F (h n*v)) (f := fun _ => F₀)
      (fun _ => M) (fun n => (hFm.comp (measurable_const.mul measurable_id)).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall (fun v => by
        simpa [Real.norm_eq_abs,abs_of_nonneg (hF _).1] using (hF (h n*v)).2))
      (by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with v hv
        exact he v hv.1)
    change Tendsto (fun n => ∫ v in Ioo (0:ℝ) 1, F (h n*v)) atTop _ at H
    simpa only [MeasureTheory.integral_const,measureReal_def,hV,ENNReal.toReal_one,one_smul] using H

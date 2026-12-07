-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.log_moment_kernel_scaling
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T13:54:20.013394+00:00
-- url     : https://prove2.me/submissions/138c732b-4fbf-4a67-90aa-e2a0c1435249

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

theorem solution (a z : ℝ) (hz : 0 ≤ z) :
    (∫⁻ s in Ioc (0 : ℝ) a,
      ENNReal.ofReal ((Real.exp (-(s*z)) - 1 + s*z) / s^2) ∂volume) =
    ENNReal.ofReal z * (∫⁻ r in Ioc (0 : ℝ) (a*z),
      ENNReal.ofReal ((Real.exp (-r) - 1 + r) / r^2) ∂volume) := by
  rcases eq_or_lt_of_le hz with h | hp
  · subst z
    simp
  let g : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal ((Real.exp (-r) - 1 + r) / r^2)
  let f : ℝ → ℝ := fun s => s*z
  let V := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) a)
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hpre : f ⁻¹' Ioc (0 : ℝ) (a*z) = Ioc 0 a := by
    ext s
    change (0 < s*z ∧ s*z ≤ a*z) ↔ 0 < s ∧ s ≤ a
    rw [mul_pos_iff_of_pos_right hp,mul_le_mul_iff_of_pos_right hp]
  have hMap : V.map f = ENNReal.ofReal z⁻¹ • (volume : Measure ℝ).restrict (Ioc 0 (a*z)) := by
    unfold V
    rw [← hpre,← Measure.restrict_map hf measurableSet_Ioc,
      Real.map_volume_mul_right hp.ne',abs_of_pos (inv_pos.mpr hp),Measure.restrict_smul]
  have hG (s : ℝ) : ENNReal.ofReal ((Real.exp (-(s*z)) - 1 + s*z) / s^2) =
      ENNReal.ofReal (z^2) * g (f s) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg z)]
    congr 1
    by_cases hs : s = 0
    · simp [hs,f]
    · change _ = z^2 * ((Real.exp (-(s*z)) - 1 + s*z) / (s*z)^2)
      field_simp [hs,hp.ne']
  calc
    _ = ENNReal.ofReal (z^2) * (∫⁻ s, g (f s) ∂V) := by
      simp_rw [hG]
      exact lintegral_const_mul _ (hg.comp hf)
    _ = _ := by
      rw [← lintegral_map hg hf,hMap,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
        ← ENNReal.ofReal_mul (sq_nonneg z)]
      have h : z^2*z⁻¹ = z := by field_simp [hp.ne']
      rw [h]

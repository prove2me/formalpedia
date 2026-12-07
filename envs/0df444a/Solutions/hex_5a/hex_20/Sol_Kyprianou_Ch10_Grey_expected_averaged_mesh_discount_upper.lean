-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.expected_averaged_mesh_discount_upper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T18:15:17.072028+00:00
-- url     : https://prove2.me/submissions/b692511d-fbff-477f-9ab4-f0ff659dba4e

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_cb.hex_1e.Thm_Kyprianou_Ch10_Grey_averaged_mesh_discount_upper_bound
import Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
open MeasureTheory Set Filter Function
open scoped ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (f : ℝ × Ω → Mass) (hf : Measurable f) (q h : ℝ) (hq : 0 ≤ q)
    (hh : 0 < h) (n : ℕ) (c : Mass)
    (hb : ∀ a ∈ Ioc (0 : ℝ) h,
      (∫⁻ w, Immigration.expNegExtended (ENNReal.ofReal (q*h) *
         ∑ i ∈ Finset.range n, f (a+(i : ℝ)*h,w)) ∂P) ≤ c) :
    (∫⁻ w, Immigration.expNegExtended (ENNReal.ofReal q *
      ∫⁻ s in Ioc (0 : ℝ) ((n : ℝ)*h), f (s,w) ∂volume) ∂P) ≤ c := by
  let V := (volume : Measure ℝ).restrict (Ioc 0 h)
  let K := fun (a : ℝ) (w : Ω) => Immigration.expNegExtended (ENNReal.ofReal (q*h) *
    ∑ i ∈ Finset.range n, f (a+(i : ℝ)*h,w))
  have he : Immigration.expNegExtended = expNegMass 1 := by
    funext z
    by_cases hz : z = ⊤ <;> simp [Immigration.expNegExtended,expNegMass,hz]
  have hcontinuous : Continuous Immigration.expNegExtended := he ▸
    (positive_laplace_kernel_continuous 1 zero_lt_one).1
  have hK : Measurable (uncurry K) := by
    apply hcontinuous.measurable.comp
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      hf.comp ((measurable_fst.add_const ((i : ℝ)*h)).prodMk measurable_snd))
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal h⁻¹ * (∫⁻ a, K a w ∂V) ∂P := by
      apply lintegral_mono
      intro w
      exact averaged_mesh_discount_upper_bound (fun s => f (s,w))
        (hf.comp (measurable_id.prodMk measurable_const)) q h hq hh n
    _ = ENNReal.ofReal h⁻¹ * ∫⁻ a, (∫⁻ w, K a w ∂P) ∂V := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have H : (∫⁻ a, (∫⁻ w, K a w ∂P) ∂V) =
          ∫⁻ w, (∫⁻ a, K a w ∂V) ∂P := lintegral_lintegral_swap hK.aemeasurable
      rw [H]
    _ ≤ ENNReal.ofReal h⁻¹ * ∫⁻ _a, c ∂V := by
      apply mul_le_mul' le_rfl
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 h)
        measurableSet_Ioc] with a ha
      exact hb a ha
    _ = c := by
      simp only [lintegral_const, V, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      rw [mul_comm c, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le),
        inv_mul_cancel₀ hh.ne', ENNReal.ofReal_one, one_mul]

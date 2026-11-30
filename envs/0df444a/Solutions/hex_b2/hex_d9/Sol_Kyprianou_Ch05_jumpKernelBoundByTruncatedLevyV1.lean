-- Prove2me | solution 1 for Kyprianou.Ch05.jumpKernelBoundByTruncatedLevyV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:28:10.429582+00:00
-- url     : https://prove2.me/submissions/cc755fb8-36a5-48ba-8ba4-7a590601499f

import Mathlib.Tactic.Ring
import Theorems.hex_bc.hex_cc.Thm_Kyprianou_Ch05_jumpPotentialKernelDoubleV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Classical
set_option autoImplicit false
open Kyprianou.Ch05

theorem solution
    (U Pi : Measure ℝ) [SigmaFinite U] [SigmaFinite Pi]
    (c : ENNReal) (hc : c ≠ ⊤)
    (hU : U ≤ c • (volume : Measure ℝ)) (hPi : Pi (Iic 0) = 0)
    (x : ℝ) (hx : 0 < x) :
    jumpPotentialKernel U Pi x (Ioi 0) (Icc 0 x) ≤
      c * ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (min x z) ∂Pi  := by
  classical
  let F : ℝ × ℝ → ENNReal := fun p =>
    if 0 ≤ p.1 ∧ p.1 ≤ x ∧ x < p.1+p.2 then 1 else 0
  have hF : Measurable F := by
    apply Measurable.ite
    · exact (measurableSet_le measurable_const measurable_fst).inter
        ((measurableSet_le measurable_fst measurable_const).inter
          (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)))
    · exact measurable_const
    · exact measurable_const
  rw [jumpPotentialKernelDoubleV1 U Pi x hx]
  change (∫⁻ v, ∫⁻ z, F (v,z) ∂Pi ∂U) ≤ _
  rw [lintegral_lintegral_swap hF.aemeasurable,← lintegral_const_mul' _ _ hc]
  have hp : ∀ᵐ z ∂Pi, 0 < z :=
    (measure_eq_zero_iff_ae_notMem.mp hPi).mono fun z hz => lt_of_not_ge hz
  have hPr : Pi.restrict (Ioi 0) = Pi := Measure.restrict_eq_self_of_ae_mem hp
  rw [hPr]
  apply lintegral_mono_ae
  filter_upwards [hp] with z hz
  let B := Icc (max 0 (x-z)) x
  have hB : MeasurableSet B := measurableSet_Icc
  have hv : ∀ v : ℝ, F (v,z) ≤ B.indicator (fun _ => (1 : ENNReal)) v := by
    intro v
    unfold F
    split_ifs with h
    · have hb : v ∈ B := ⟨max_le h.1 (by linarith [h.2.2]),h.2.1⟩
      rw [Set.indicator_of_mem hb]
    · exact bot_le
  calc
    _ ≤ ∫⁻ v, B.indicator (fun _ => (1:ENNReal)) v ∂U := lintegral_mono hv
    _ = U B := by rw [lintegral_indicator_const hB,one_mul]
    _ ≤ (c • (volume : Measure ℝ)) B := Measure.le_iff'.mp hU B
    _ = c * ENNReal.ofReal (min x z) := by
      rw [Measure.smul_apply,smul_eq_mul,Real.volume_Icc]
      congr 2
      by_cases h : x ≤ z
      · rw [max_eq_left (sub_nonpos.mpr h),min_eq_left h,sub_zero]
      · have hh : z ≤ x := le_of_not_ge h
        rw [max_eq_right (sub_nonneg.mpr hh),min_eq_right hh]
        ring

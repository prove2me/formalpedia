-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.tiltedKernelLaplaceENN
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:43:49.886062+00:00
-- url     : https://prove2.me/submissions/e1272ab1-db5a-4992-a135-7dc9afbc9e7d

import Theorems.hex_18.hex_7d.Thm_Kyprianou_Ch05_WorkerF_shiftedExpComplementENN
import Theorems.hex_e7.hex_5d.Thm_Kyprianou_Ch05_WorkerF_kernelWeightPointwise
import Theorems.hex_c2.hex_11.Thm_Kyprianou_Ch05_WorkerF_tiltedComplementPointwise
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Exponential tilting and the shifted complement layer-cake identity evaluate the positive jump-kernel Laplace transform. -/
theorem solution
    (Pi : Measure ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    (∫⁻ v in Ioi (0 : ℝ),
      ENNReal.ofReal (a * Real.exp (-a*v)) *
        (∫⁻ z in Ioi v, ENNReal.ofReal (Real.exp (a*z)) ∂Pi) *
        ENNReal.ofReal (Real.exp (-b*v))) =
    ENNReal.ofReal (a/(a+b)) *
      (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (a*z)-Real.exp (-b*z)) ∂Pi) := by
  let g : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (a*z))
  let ν := Pi.withDensity g
  have hg : Measurable g := by fun_prop
  have hν (v : ℝ) : ν (Ioi v) = ∫⁻ z in Ioi v, g z ∂Pi :=
    withDensity_apply g measurableSet_Ioi
  have hm : Measurable (fun v : ℝ => ν (Ioi v)) :=
    Antitone.measurable (fun x y hxy => measure_mono (Ioi_subset_Ioi hxy))
  have hw : Measurable (fun v : ℝ =>
      ν (Ioi v) * ENNReal.ofReal ((a+b)*Real.exp (-(a+b)*v))) :=
    hm.mul (by fun_prop)
  have hab : 0 < a+b := add_pos_of_pos_of_nonneg ha hb
  have hcomp := Kyprianou.Ch05.WorkerF.shiftedExpComplementENN ν 0 (a+b) hab
  simp only [zero_add, sub_zero] at hcomp
  calc
    _ = ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (a/(a+b)) *
          (ν (Ioi v) * ENNReal.ofReal ((a+b)*Real.exp (-(a+b)*v))) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro v hv
      change ENNReal.ofReal (a * Real.exp (-a*v)) *
          (∫⁻ z in Ioi v, g z ∂Pi) * ENNReal.ofReal (Real.exp (-b*v)) =
        ENNReal.ofReal (a/(a+b)) *
          (ν (Ioi v) * ENNReal.ofReal ((a+b)*Real.exp (-(a+b)*v)))
      rw [hν]
      calc
        _ = (ENNReal.ofReal (a * Real.exp (-a*v)) *
            ENNReal.ofReal (Real.exp (-b*v))) * (∫⁻ z in Ioi v, g z ∂Pi) := by ac_rfl
        _ = _ := by
          rw [Kyprianou.Ch05.WorkerF.kernelWeightPointwise a b v ha hb]
          ac_rfl
    _ = ENNReal.ofReal (a/(a+b)) *
          (∫⁻ v in Ioi (0 : ℝ),
            ν (Ioi v) * ENNReal.ofReal ((a+b)*Real.exp (-(a+b)*v))) :=
      lintegral_const_mul _ hw
    _ = _ := by
      rw [← hcomp]
      change ENNReal.ofReal (a/(a+b)) *
          (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (1-Real.exp (-(a+b)*z)) ∂Pi.withDensity g) = _
      rw [setLIntegral_withDensity_eq_setLIntegral_mul Pi hg (by fun_prop) measurableSet_Ioi]
      congr 1
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro z hz
      exact Kyprianou.Ch05.WorkerF.tiltedComplementPointwise a b z ha.le hb hz

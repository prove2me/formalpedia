-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.tiltedKernelTailENN
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T08:58:37.194275+00:00
-- url     : https://prove2.me/submissions/1cf61fd2-b54e-4104-9c3e-92291390bc8b

import Theorems.hex_18.hex_7d.Thm_Kyprianou_Ch05_WorkerF_shiftedExpComplementENN
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Translate the positive tail by its threshold and apply the tilted layer-cake identity to evaluate its mass exactly. -/
theorem solution
    (Pi : Measure ℝ) (a u : ℝ) (ha : 0 < a) :
    (∫⁻ v in Ioi u, ENNReal.ofReal (a * Real.exp (-a*v)) *
        (∫⁻ z in Ioi v, ENNReal.ofReal (Real.exp (a*z)) ∂Pi)) =
      ENNReal.ofReal (Real.exp (-a*u)) *
        (∫⁻ z in Ioi u, ENNReal.ofReal (Real.exp (a*z)-Real.exp (a*u)) ∂Pi) := by
  let g : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (a*z))
  let ν := Pi.withDensity g
  let f : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal (a * Real.exp (-a*v)) * ν (Ioi v)
  have hg : Measurable g := by fun_prop
  have hν (v : ℝ) : ν (Ioi v) = ∫⁻ z in Ioi v, g z ∂Pi :=
    withDensity_apply g measurableSet_Ioi
  have hm : Measurable (fun v : ℝ => ν (Ioi v)) :=
    Antitone.measurable (fun x y hxy => measure_mono (Ioi_subset_Ioi hxy))
  have hf : Measurable f := (by fun_prop : Measurable (fun v : ℝ =>
    ENNReal.ofReal (a * Real.exp (-a*v)))).mul hm
  have hw : Measurable (fun y : ℝ =>
      ν (Ioi (u+y)) * ENNReal.ofReal (a*Real.exp (-a*y))) :=
    (hm.comp (by fun_prop)).mul (by fun_prop)
  have hmp : MeasurePreserving (fun y : ℝ => y+u) volume volume :=
    measurePreserving_add_right volume u
  have hpre : (fun y : ℝ => y+u) ⁻¹' Ioi u = Ioi 0 := by
    ext y
    change u < y+u ↔ 0 < y
    constructor <;> intro h <;> linarith
  have hshift := hmp.setLIntegral_comp_preimage (s := Ioi u) measurableSet_Ioi hf
  rw [hpre] at hshift
  calc
    _ = ∫⁻ v in Ioi u, f v := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro v hv
      change _ = ENNReal.ofReal (a * Real.exp (-a*v)) * ν (Ioi v)
      rw [hν]
    _ = ∫⁻ y in Ioi (0 : ℝ), f (y+u) := hshift.symm
    _ = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a*u)) *
        (ν (Ioi (u+y)) * ENNReal.ofReal (a*Real.exp (-a*y))) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro y hy
      change ENNReal.ofReal (a*Real.exp (-a*(y+u))) * ν (Ioi (y+u)) =
        ENNReal.ofReal (Real.exp (-a*u)) *
          (ν (Ioi (u+y)) * ENNReal.ofReal (a*Real.exp (-a*y)))
      have he : a*Real.exp (-a*(y+u)) =
          Real.exp (-a*u)*(a*Real.exp (-a*y)) := by
        rw [show -a*(y+u) = -a*u + -a*y by ring, Real.exp_add]
        ring
      rw [he, ENNReal.ofReal_mul (Real.exp_pos _).le, add_comm y u]
      ac_rfl
    _ = ENNReal.ofReal (Real.exp (-a*u)) *
        (∫⁻ y in Ioi (0 : ℝ), ν (Ioi (u+y)) * ENNReal.ofReal (a*Real.exp (-a*y))) :=
      lintegral_const_mul _ hw
    _ = _ := by
      rw [← Kyprianou.Ch05.WorkerF.shiftedExpComplementENN ν u a ha]
      change _ * (∫⁻ z in Ioi u, ENNReal.ofReal (1-Real.exp (-a*(z-u))) ∂Pi.withDensity g) = _
      rw [setLIntegral_withDensity_eq_setLIntegral_mul Pi hg (by fun_prop) measurableSet_Ioi]
      congr 1
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro z hz
      change ENNReal.ofReal (Real.exp (a*z)) *
        ENNReal.ofReal (1-Real.exp (-a*(z-u))) =
          ENNReal.ofReal (Real.exp (a*z)-Real.exp (a*u))
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring

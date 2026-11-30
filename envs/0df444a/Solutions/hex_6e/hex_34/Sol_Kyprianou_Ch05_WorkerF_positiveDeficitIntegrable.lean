-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.positiveDeficitIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T08:57:39.25605+00:00
-- url     : https://prove2.me/submissions/0e8b5f8c-3244-48a2-917f-60f03e4ec081

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The exponential deficit on positive jumps is bounded by max(1,b) times min(1,z), which is integrable by the Levy measure condition. -/
theorem solution
    (Pi : Measure ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hmin : (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (min 1 z) ∂Pi) < ⊤) :
    IntegrableOn (fun z : ℝ => 1 - Real.exp (-b*z)) (Ioi 0) Pi := by
  have hm : IntegrableOn (fun z : ℝ => min 1 z) (Ioi 0) Pi := by
    apply (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) ?_).mp hmin.ne
    filter_upwards [ae_restrict_mem (μ := Pi) (measurableSet_Ioi (a := (0 : ℝ)))]
      with z hz
    exact le_min zero_le_one (show 0 ≤ z from hz.le)
  apply (hm.const_mul (max 1 b)).mono' (by fun_prop)
  filter_upwards [ae_restrict_mem (μ := Pi) (measurableSet_Ioi (a := (0 : ℝ)))]
    with z hz
  have hz' : 0 < z := hz
  have hn : 0 ≤ 1 - Real.exp (-b*z) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hz'.le))
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  rcases le_total z 1 with h | h
  · rw [min_eq_right h]
    have hle := Real.add_one_le_exp (-b*z)
    have hbound := mul_le_mul_of_nonneg_right (le_max_right 1 b) hz'.le
    linarith
  · rw [min_eq_left h,mul_one]
    linarith [Real.exp_pos (-b*z),le_max_left (1 : ℝ) b]

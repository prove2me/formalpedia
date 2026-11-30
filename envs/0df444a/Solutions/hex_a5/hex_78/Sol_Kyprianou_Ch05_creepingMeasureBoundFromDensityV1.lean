-- Prove2me | solution 1 for Kyprianou.Ch05.creepingMeasureBoundFromDensityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:28:32.165944+00:00
-- url     : https://prove2.me/submissions/1156fa51-b47d-4f11-8bea-b445eb6d6ee9

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false
open Kyprianou.Ch05

theorem solution
    (p : ℝ → ℝ) (V : Measure ℝ) (d : ℝ) (hd : 0 < d)
    (hp : ∀ x : ℝ, 0 < x → p x ≤ 1)
    (hId : ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun x => ENNReal.ofReal (p x)) = ENNReal.ofReal d • V) :
    V ≤ (ENNReal.ofReal d)⁻¹ • (volume : Measure ℝ)  := by
  apply Measure.le_iff.mpr
  intro B hB
  have he := congrArg (fun m : Measure ℝ => m B) hId
  rw [withDensity_apply _ hB,Measure.smul_apply,smul_eq_mul] at he
  have hb : ENNReal.ofReal d * V B ≤ volume B := by
    rw [← he]
    calc
      _ ≤ ∫⁻ x in B, (1 : ENNReal) ∂((volume : Measure ℝ).restrict (Ioi 0)) := by
        apply lintegral_mono_ae
        have hh : ∀ᵐ x ∂(((volume : Measure ℝ).restrict (Ioi 0)).restrict B), 0 < x :=
          ae_mono Measure.restrict_le_self (ae_restrict_mem measurableSet_Ioi)
        filter_upwards [hh] with x hx
        exact (ENNReal.ofReal_le_ofReal (hp x hx)).trans_eq ENNReal.ofReal_one
      _ ≤ volume B := by
        simp only [lintegral_const,one_mul,Measure.restrict_apply_univ]
        exact Measure.restrict_le_self B
  rw [Measure.smul_apply,smul_eq_mul]
  calc
    V B = (ENNReal.ofReal d)⁻¹ * (ENNReal.ofReal d * V B) := by
      rw [← mul_assoc,ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hd))
        ENNReal.ofReal_ne_top,one_mul]
    _ ≤ _ := mul_le_mul_right hb _

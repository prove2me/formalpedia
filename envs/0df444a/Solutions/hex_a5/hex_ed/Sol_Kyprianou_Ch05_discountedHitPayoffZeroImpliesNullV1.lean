-- Prove2me | solution 1 for Kyprianou.Ch05.discountedHitPayoffZeroImpliesNullV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:46:51.527816+00:00
-- url     : https://prove2.me/submissions/e692ff4b-f5ea-4d36-81c5-02a518cb2b3e

import Mathlib
open MeasureTheory Filter Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A measurable nonnegative discounted hitting payoff with zero expectation vanishes almost surely. Every actual positive-time hit supplies a strictly positive summand. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (x : ℝ)
    (hm : AEMeasurable (fun ω => ⨆ t : Ioi (0 : ℝ≥0),
        if X t ω = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0) P)
    (hz : (∫⁻ ω, ⨆ t : Ioi (0 : ℝ≥0),
        if X t ω = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P) = 0) :
    P {ω | ∃ t : ℝ≥0, 0 < t ∧ X t ω = x} = 0 := by
  classical
  let F (ω : Ω) := ⨆ t : Ioi (0 : ℝ≥0),
    if X t ω = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0
  have hzero : ∀ᵐ ω ∂P, F ω = 0 := (lintegral_eq_zero_iff' hm).mp hz
  apply measure_mono_null (t := {ω | ¬ F ω = 0}) ?_ (ae_iff.mp hzero)
  rintro ω ⟨t, ht, he⟩ hn
  have hle := le_iSup (fun s : Ioi (0 : ℝ≥0) =>
    if X s ω = x then ENNReal.ofReal (Real.exp (-((s : ℝ≥0) : ℝ))) else 0) ⟨t, ht⟩
  change (if X t ω = x then ENNReal.ofReal (Real.exp (-(t : ℝ))) else 0) ≤ F ω at hle
  rw [if_pos he, hn] at hle
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).not_ge hle


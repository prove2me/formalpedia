-- Prove2me | solution 1 for Kyprianou.Ch05.discountedHitPayoffHorizonBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:43:19.985457+00:00
-- url     : https://prove2.me/submissions/febf364e-67b3-4663-9b37-69e8244914b0

import Mathlib
open MeasureTheory Filter Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A discounted hitting payoff is at most the indicator of any measurable event covering hits by T plus the deterministic discount exp(-T). Integrate the pointwise bound. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (x : ℝ) (T : ℝ≥0)
    (A : Set Ω) (hA : MeasurableSet A)
    (hcover : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ≥0) T, X t ω = x → ω ∈ A) :
    (∫⁻ ω, ⨆ t : Ioi (0 : ℝ≥0),
        if X t ω = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P)
      ≤ P A + ENNReal.ofReal (Real.exp (-(T : ℝ))) := by
  classical
  let c := ENNReal.ofReal (Real.exp (-(T : ℝ)))
  let I := A.indicator (fun _ : Ω => (1 : ℝ≥0∞))
  calc
    _ ≤ ∫⁻ ω, I ω + c ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hcover] with ω hω
      apply iSup_le
      intro t
      by_cases he : X t ω = x
      · rw [if_pos he]
        by_cases ht : (t : ℝ≥0) ≤ T
        · have hmem := hω t ⟨zero_le, ht⟩ he
          have hb : ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) ≤ 1 := by
            apply ENNReal.ofReal_le_one.mpr
            exact (Real.exp_le_exp.mpr (neg_nonpos.mpr (NNReal.coe_nonneg _))).trans_eq Real.exp_zero
          exact hb.trans (by simp [I, hmem])
        · have hT : (T : ℝ) ≤ ((t : ℝ≥0) : ℝ) := by exact_mod_cast le_of_not_ge ht
          have hb : ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) ≤ c :=
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hT))
          exact hb.trans (le_add_of_nonneg_left bot_le)
      · simp [he]
    _ = P A + c := by
      rw [lintegral_add_left (measurable_const.indicator hA), lintegral_indicator_const hA,
        one_mul, lintegral_const, measure_univ, mul_one]


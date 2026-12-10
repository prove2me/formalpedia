-- Prove2me | solution 1 for Mata2024.Bridges.measurableFiniteUnitEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:34:51.575985+00:00
-- url     : https://prove2.me/submissions/2494b368-fb64-4d03-840a-92908961bcb7

import Mathlib
open MeasureTheory
open scoped NNReal ENNReal

set_option maxHeartbeats 2000000
theorem solution :
    Measurable (fun z : ℝ≥0 × (ℝ≥0 → ℝ) =>
      ∑ j ∈ Finset.range (⌊(z.1 : ℝ)⌋₊+1), ⨆ r : ℚ, ENNReal.ofReal
        (|z.2 ((j : ℝ≥0)+min 1 (Real.toNNReal (r : ℝ)))-z.2 j|)) := by
  let U (j : ℕ) (f : ℝ≥0 → ℝ) : ℝ≥0∞ := ⨆ r : ℚ, ENNReal.ofReal
    (|f ((j : ℝ≥0)+min 1 (Real.toNNReal (r : ℝ)))-f j|)
  have hU (j : ℕ) : Measurable (U j) := by
    apply Measurable.iSup
    intro r
    have hu : Measurable (fun f : ℝ≥0 → ℝ => f ((j:ℝ≥0) + min 1 (Real.toNNReal (r:ℝ)))) :=
      measurable_pi_apply _
    have hl : Measurable (fun f : ℝ≥0 → ℝ => f j) := measurable_pi_apply _
    exact ENNReal.measurable_ofReal.comp (hu.sub hl).abs
  let G (z : ℕ × (ℝ≥0 → ℝ)) := ∑ j ∈ Finset.range (z.1+1), U j z.2
  have hG : Measurable G := by
    apply measurable_from_prod_countable_right
    intro n
    change Measurable (fun f : ℝ≥0 → ℝ => ∑ j ∈ Finset.range (n+1), U j f)
    exact Finset.measurable_sum _ fun j _ => hU j
  have hm : Measurable (fun z : ℝ≥0 × (ℝ≥0 → ℝ) => (⌊(z.1 : ℝ)⌋₊, z.2)) :=
    ((Nat.measurable_floor.comp measurable_coe_nnreal_real).comp measurable_fst).prodMk measurable_snd
  change Measurable (G ∘ (fun z : ℝ≥0 × (ℝ≥0 → ℝ) => (⌊(z.1 : ℝ)⌋₊, z.2)))
  exact hG.comp hm

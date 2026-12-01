-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_mono_counts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T03:21:47.046837+00:00
-- url     : https://prove2.me/submissions/fe99996c-0835-4fe1-9518-730a7eb716ac

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_5c.hex_03.Thm_BOLDSelect_Balance_gammaRate_le_of_mem_uIcc

open MeasureTheory Filter Topology Set
open scoped ENNReal

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (N N' : Fin M → ℕ)
    (θ : Fin M → ℝ) (x y : Fin M)
    (hPx : IsProbabilityMeasure (Fam x (θ x))) (hix : Integrable id (Fam x (θ x)))
    (hmx : ∫ t, t ∂(Fam x (θ x)) = θ x)
    (hPy : IsProbabilityMeasure (Fam y (θ y))) (hiy : Integrable id (Fam y (θ y)))
    (hmy : ∫ t, t ∂(Fam y (θ y)) = θ y)
    (hdx : ∀ u ∈ uIcc (θ x) (θ y), (u, θ x) ∈ effDom Fam x)
    (hdy : ∀ u ∈ uIcc (θ x) (θ y), (u, θ y) ∈ effDom Fam y)
    (hNx : N x ≤ N' x) (hNy : N y ≤ N' y) :
    gammaRate Fam N θ x y ≤ gammaRate Fam N' θ x y := by
  have hr : root Fam N' θ x y ∈ uIcc (θ x) (θ y) := by
    unfold root
    split_ifs with h
    · exact h.choose_spec.1
    · exact left_mem_uIcc
  calc gammaRate Fam N θ x y
      ≤ (N x : ℝ≥0∞) * rateE Fam x (root Fam N' θ x y) (θ x) +
          (N y : ℝ≥0∞) * rateE Fam y (root Fam N' θ x y) (θ y) :=
        gammaRate_le_of_mem_uIcc Fam N θ x y hPx hix hmx hPy hiy hmy hdx hdy _ hr
    _ ≤ (N' x : ℝ≥0∞) * rateE Fam x (root Fam N' θ x y) (θ x) +
          (N' y : ℝ≥0∞) * rateE Fam y (root Fam N' θ x y) (θ y) := by
        gcongr
    _ = gammaRate Fam N' θ x y := rfl


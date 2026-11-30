-- Prove2me | solution 1 for Hs_le_log_d
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:52:59.942472+00:00
-- url     : https://prove2.me/submissions/183ecbc5-39ad-4e1f-8c8a-4274c80aa844

import Definitions.hex_4d.hex_81.Def_QuantumInfo_ClassicalInfo_Distribution
import Definitions.hex_67.hex_2a.Def_QuantumInfo_ClassicalInfo_Entropy
import Definitions.hex_7a.hex_4c.Def_QuantumInfo_ClassicalInfo_Prob
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog



/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/

/-! # Shannon entropy

Definitions and facts about the Shannon entropy function -x*ln(x), both on a single
variable and on a distribution.

There is significant overlap with `Real.negMulLog` and `Real.binEntropy` in Mathlib,
and probably these files could be combined in some form. -/

open NNReal

variable {α β : Type*} [Fintype α] [Fintype β]

theorem solution (d : ProbDistribution α) : Hₛ d ≤ Real.log (Fintype.card α) := by
  --Thanks Aristotle
  by_cases h : Fintype.card α = 0
  · simp_all [Hₛ, Fintype.card_eq_zero_iff.mp h]
  -- Since the sum of the probabilities is 1, we can apply Jensen's inequality for the
    -- convex function -x log x.
  have h_jensen {p : α → ℝ} (hsum : ∑ i, p i = 1) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
      -∑ i, p i * (p i).log ≤ Real.log (Fintype.card α) := by
    have h_jensen : (∑ i, (Fintype.card α : ℝ)⁻¹ * p i) * (∑ i, (Fintype.card α : ℝ)⁻¹ * p i).log ≤
          (∑ i, (Fintype.card α : ℝ)⁻¹ * (p i * (p i).log)) := by
      have h_convex : ConvexOn ℝ (Set.Icc 0 1) (fun x ↦ x * Real.log x) :=
        Real.convexOn_mul_log.subset Set.Icc_subset_Ici_self (convex_Icc 0 1)
      convert h_convex.map_sum_le _ _ _ <;> aesop
    simp_rw [← Finset.mul_sum, hsum, mul_one, Real.log_inv] at h_jensen
    have : 0 < (Fintype.card α : ℝ)⁻¹ := by positivity
    have := mul_inv_cancel₀ <| show (Fintype.card α : ℝ) ≠ 0 by positivity
    nlinarith
  simpa [Hₛ, H₁, Real.negMulLog] using
    (h_jensen (p := fun i => (d.prob i : ℝ)) d.2 (fun i => (d.prob i).2))

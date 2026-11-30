-- Prove2me | solution 1 for NullCone.WeightedSwap.signed_amplitude_eq_overlap
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T22:40:57.631138+00:00
-- url     : https://prove2.me/submissions/42f3989a-7508-41ca-8f01-264a4f3494a3

import Definitions.hex_3e.hex_b3.Def_NullConeWeightedSwap
import Mathlib.Tactic.Ring

open Finset NullCone.WeightedSwap
open scoped BigOperators ComplexConjugate

private theorem change_of_real_pair (z : ℂ) (a b : ℝ) :
    swapChange z (a : ℂ) (b : ℂ) = 2 * a * b * (1 - z.re) := by
  simp [swapChange, swapForm, Complex.add_re, Complex.mul_re]
  ring

private def indicator (p : Prop) [Decidable p] : ℝ := if p then 1 else 0

private theorem sum_indicator {ι : Type*} [DecidableEq ι] {s t : Finset ι} (h : t ⊆ s) :
    (∑ j ∈ s, indicator (j ∈ t)) = (t.card : ℝ) := by
  simp [indicator, Finset.inter_eq_right.mpr h]

private theorem signed_block_eq (w₀ w₁ δ : ℝ) (z : ℂ) (a b : Prop)
    [Decidable a] [Decidable b] (h₀ : 0 ≤ w₀) (h₁ : 0 ≤ w₁) :
    signedBlock z δ (if a then (Real.sqrt w₀ : ℂ) else 0)
        (if b then (Real.sqrt w₁ : ℂ) else 0) =
      (2 * Real.sqrt w₀ * Real.sqrt w₁ * (1 - z.re)) * indicator (a ∧ b) -
        δ / 2 * (w₀ * indicator a + w₁ * indicator b) := by
  have sq₀ := Real.mul_self_sqrt h₀
  have sq₁ := Real.mul_self_sqrt h₁
  by_cases ha : a <;> by_cases hb : b <;>
    simp [signedBlock, indicator, ha, hb, ← Complex.ofReal_zero,
      change_of_real_pair, Complex.add_re, Complex.mul_re, sq₀, sq₁]

theorem solution {ι : Type*} [DecidableEq ι] (w₀ w₁ : ℝ) (z : ℂ) (A B : Finset ι)
    (h₀ : 0 < w₀) (h₁ : 0 < w₁) :
    referenceResponse w₀ w₁ z =
      2 * Real.sqrt w₀ * Real.sqrt w₁ * (1 - z.re) / (w₀ + w₁) ∧
    signedAmplitude w₀ w₁ z A B = referenceResponse w₀ w₁ z *
      ((w₀ + w₁) * ((A ∩ B).card : ℝ) - (w₀ * A.card + w₁ * B.card) / 2) := by
  have hmass : w₀ + w₁ ≠ 0 := ne_of_gt (add_pos h₀ h₁)
  have href : referenceResponse w₀ w₁ z =
      2 * Real.sqrt w₀ * Real.sqrt w₁ * (1 - z.re) / (w₀ + w₁) := by
    rw [referenceResponse, change_of_real_pair]
  refine ⟨href, ?_⟩
  have overlap : A ∩ B ⊆ A ∪ B := inter_subset_left.trans subset_union_left
  have scale : referenceResponse w₀ w₁ z * (w₀ + w₁) =
      2 * Real.sqrt w₀ * Real.sqrt w₁ * (1 - z.re) := by
    rw [href, div_mul_cancel₀ _ hmass]
  calc
    _ = ∑ j ∈ A ∪ B, (
        (2 * Real.sqrt w₀ * Real.sqrt w₁ * (1 - z.re)) * indicator (j ∈ A ∩ B) -
          referenceResponse w₀ w₁ z / 2 *
            (w₀ * indicator (j ∈ A) + w₁ * indicator (j ∈ B))) := by
      simp only [signedAmplitude, signed_block_eq _ _ _ _ _ _ h₀.le h₁.le, mem_inter]
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_indicator overlap,
        sum_indicator subset_union_left, sum_indicator subset_union_right, ← scale]
      ring

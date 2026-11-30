-- Prove2me | solution 1 for Auto.aux_mainTwisted_finset_four_family_square
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:36:08.049299+00:00
-- url     : https://prove2.me/submissions/583378f9-4e11-4fa6-a6de-353963876406

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{ι : Type*} (s : Finset ι)
    (a b c d : ι → ℝ≥0∞) :
    (∑ i ∈ s, (a i + b i + c i + d i) ^ 2) ≤
      4 * ((∑ i ∈ s, a i ^ 2) + (∑ i ∈ s, b i ^ 2) +
        (∑ i ∈ s, c i ^ 2) + (∑ i ∈ s, d i ^ 2)) := by
  have hpt : ∀ i ∈ s, (a i + b i + c i + d i) ^ 2 ≤ 4 * (a i ^ 2 + b i ^ 2 + c i ^ 2 + d i ^ 2) := by
    intro i _
    have a' := a i; have b' := b i
    rcases eq_or_ne (a i) ⊤ with ha | ha
    · simp [ha]
    rcases eq_or_ne (b i) ⊤ with hb | hb
    · simp [hb]
    rcases eq_or_ne (c i) ⊤ with hc | hc
    · simp [hc]
    rcases eq_or_ne (d i) ⊤ with hd | hd
    · simp [hd]
    generalize a i = x at ha ⊢
    generalize b i = y at hb ⊢
    generalize c i = z at hc ⊢
    generalize d i = w at hd ⊢
    lift x to ℝ≥0 using ha
    lift y to ℝ≥0 using hb
    lift z to ℝ≥0 using hc
    lift w to ℝ≥0 using hd
    have : ((x : ℝ) + y + z + w) ^ 2 ≤ 4 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2 + (z : ℝ) ^ 2 + (w : ℝ) ^ 2) := by
      nlinarith [sq_nonneg ((x : ℝ) - y), sq_nonneg ((x : ℝ) - z), sq_nonneg ((x : ℝ) - w),
        sq_nonneg ((y : ℝ) - z), sq_nonneg ((y : ℝ) - w), sq_nonneg ((z : ℝ) - w)]
    have h2 : (x + y + z + w) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by exact_mod_cast this
    exact_mod_cast h2
  calc (∑ i ∈ s, (a i + b i + c i + d i) ^ 2) ≤ ∑ i ∈ s, 4 * (a i ^ 2 + b i ^ 2 + c i ^ 2 + d i ^ 2) :=
        Finset.sum_le_sum hpt
    _ = _ := by rw [← Finset.mul_sum]; simp only [Finset.sum_add_distrib]

-- Prove2me | solution 1 for Suzuki2026.hamming_from_bias
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:10:46.571765+00:00
-- url     : https://prove2.me/submissions/03ab0da0-d40f-464d-9142-d21bf11cb705

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib

open Matrix

open Suzuki2026

theorem solution {n : ℕ} (Tm : Bits n → Bits n → ℝ) (hrow : ∀ x, ∑ z, Tm x z = 1) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ x, ∑ z, (hamming x z : ℝ) * Tm x z =
      (n : ℝ) / 2 * (1 - (n : ℝ)⁻¹ * ∑ i, ((2 : ℝ) ^ n)⁻¹ *
        ∑ x, ∑ z, (if x i = z i then 1 else -1) * Tm x z) := by
  have hham : ∀ x z : Bits n,
      ∑ i : Fin n, (if x i = z i then (1:ℝ) else -1) = (n:ℝ) - 2 * (hamming x z : ℝ) := by
    intro x z
    unfold hamming
    have h1 : ∀ i : Fin n,
        (if x i = z i then (1:ℝ) else -1) = 1 - 2 * (if x i ≠ z i then 1 else 0) := by
      intro i
      by_cases h : x i = z i
      · simp [h]
      · simp [h]; norm_num
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp
  have hcard : (Fintype.card (Bits n) : ℝ) = 2 ^ n := by simp [Bits]
  have hpos : (0:ℝ) < 2 ^ n := by positivity
  have hx : ∀ x : Bits n,
      ∑ i : Fin n, ∑ z : Bits n, (if x i = z i then (1:ℝ) else -1) * Tm x z =
        1 * (n:ℝ) - 2 * ∑ z, (hamming x z : ℝ) * Tm x z := by
    intro x
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hham, sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hrow, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intros; ring
  have hsum : ∑ i : Fin n, ((2 : ℝ) ^ n)⁻¹ *
        ∑ x : Bits n, ∑ z : Bits n, (if x i = z i then (1:ℝ) else -1) * Tm x z
      = (n:ℝ) - 2 * (((2 : ℝ) ^ n)⁻¹ * ∑ x : Bits n, ∑ z : Bits n, (hamming x z : ℝ) * Tm x z) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hx]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hcard]
    field_simp
    rw [Finset.mul_sum]
  rw [hsum]
  by_cases hn : n = 0
  · subst hn
    simp [hamming]
  · have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
    ring

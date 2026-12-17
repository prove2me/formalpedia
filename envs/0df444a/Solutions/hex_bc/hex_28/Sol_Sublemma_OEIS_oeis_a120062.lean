-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a120062
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:31:41.582261+00:00
-- url     : https://prove2.me/submissions/5cab9f97-2182-42b8-acc9-cbe4e2a8385f

import Mathlib
import Definitions.hex_c4.hex_40.Def_Sublemma_Rem_oeis_a120062

set_option autoImplicit false

open Problem

-- Bound lemma `key` and parity reduction from the merged proof by @Genbox.

namespace Problem

lemma key (r x y z : ℤ) (hr : 1 ≤ r) (hz : 1 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (h : x * y * z = r ^ 2 * (x + y + z)) : x + y ≤ r ^ 4 + 3 * r ^ 2 + 1 := by
  have hxy : 1 ≤ x := by linarith
  have hy1 : 1 ≤ y := by linarith
  have e : (z * x - r ^ 2) * (z * y - r ^ 2) = r ^ 2 * (r ^ 2 + z ^ 2) := by
    have : (z * x - r ^ 2) * (z * y - r ^ 2) = z * (x * y * z) - r ^ 2 * z * (x + y) + r ^ 4 := by ring
    rw [this, h]; ring
  have hX : 0 < z * x - r ^ 2 := by
    by_contra hneg
    push_neg at hneg
    have hY : z * y - r ^ 2 ≤ 0 := by nlinarith
    have hr2 : 0 < r ^ 2 := by positivity
    have h1 : 0 ≤ (r ^ 2 - z * x) := by linarith
    have h2 : 0 ≤ (r ^ 2 - z * y) := by linarith
    have h3 : r ^ 2 - z * x < r ^ 2 := by nlinarith
    have h4 : r ^ 2 - z * y < r ^ 2 := by nlinarith
    have : (r ^ 2 - z * x) * (r ^ 2 - z * y) < r ^ 2 * r ^ 2 := by nlinarith
    nlinarith [sq_nonneg z]
  have hY : 0 < z * y - r ^ 2 := by
    by_contra hneg
    push_neg at hneg
    nlinarith [sq_nonneg z]
  have hsum : (z * x - r ^ 2) + (z * y - r ^ 2) ≤ 1 + r ^ 2 * (r ^ 2 + z ^ 2) := by
    nlinarith
  have hz2 : z ^ 2 ≤ 3 * r ^ 2 := by
    have h1 : z * z * x ≤ x * y * z := by nlinarith [mul_pos (by linarith : (0:ℤ) < x) (by linarith : (0:ℤ) < z)]
    have h2 : r ^ 2 * (x + y + z) ≤ r ^ 2 * (3 * x) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : z * z * x ≤ 3 * r ^ 2 * x := by nlinarith
    exact le_of_mul_le_mul_right (by nlinarith : z ^ 2 * x ≤ 3 * r ^ 2 * x) (by linarith : (0:ℤ) < x)
  have hC : r ^ 2 * z ≤ (1 + r ^ 2) ^ 2 := by
    have : (r ^ 2 * z) ^ 2 ≤ ((1 + r ^ 2) ^ 2) ^ 2 := by
      have : (r ^ 2 * z) ^ 2 = r ^ 4 * z ^ 2 := by ring
      rw [this]
      nlinarith [pow_pos (by linarith : (0:ℤ) < r) 4, pow_pos (by linarith : (0:ℤ) < r) 6, pow_pos (by linarith : (0:ℤ) < r) 2]
    by_contra hlt
    push_neg at hlt
    nlinarith [sq_nonneg ((1 + r ^ 2) ^ 2), pow_pos (by linarith : (0:ℤ) < r) 2]
  have hfin : z * (x + y) ≤ z * (r ^ 4 + 3 * r ^ 2 + 1) := by
    have : (z - 1) * ((1 + r ^ 2) ^ 2 - r ^ 2 * z) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    nlinarith
  exact le_of_mul_le_mul_left hfin (by linarith)

end Problem

theorem solution : ∀ n : ℕ, 1 ≤ n →
    (∃ a b : ℕ, HasInradius n a b (n ^ 4 + 3 * n ^ 2 + 1)) ∧
    ∀ a b c : ℕ, HasInradius n a b c → c ≤ n ^ 4 + 3 * n ^ 2 + 1 := by
  intro n hn
  refine ⟨⟨n ^ 2 + 2, n ^ 4 + 2 * n ^ 2 + 1, ?_⟩, ?_⟩
  · unfold Problem.HasInradius
    refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
    · nlinarith [sq_nonneg n]
    · nlinarith [sq_nonneg n]
    · nlinarith [sq_nonneg n]
    · push_cast; ring
  · rintro a b c ⟨ha, hab, hbc, hc, he⟩
    obtain ⟨t, ht⟩ : Even ((a : ℤ) + b + c) := by
      by_contra hodd
      obtain ⟨k, hk⟩ := Int.not_even_iff_odd.1 hodd
      have h4 : Odd (((b : ℤ) + c - a) * ((a : ℤ) + c - b) * ((a : ℤ) + b - c)) :=
        (Odd.mul (⟨k - a, by omega⟩ : Odd ((b : ℤ) + c - a)) ⟨k - b, by omega⟩).mul ⟨k - c, by omega⟩
      rw [he] at h4
      exact Int.not_even_iff_odd.2 h4 ⟨2 * n ^ 2 * (a + b + c), by ring⟩
    rw [show (b : ℤ) + c - a = 2 * (t - a) by omega, show (a : ℤ) + c - b = 2 * (t - b) by omega,
      show (a : ℤ) + b - c = 2 * (t - c) by omega, ht] at he
    have := Problem.key n (t - a) (t - b) (t - c) (by exact_mod_cast hn)
      (by omega) (by omega) (by omega) (by rw [show t - a + (t - b) + (t - c) = t by omega]; linarith)
    zify
    linarith

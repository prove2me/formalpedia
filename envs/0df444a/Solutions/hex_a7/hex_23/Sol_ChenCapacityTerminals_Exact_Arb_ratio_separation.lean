-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Arb.ratio_separation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:46:04.27742+00:00
-- url     : https://prove2.me/submissions/c4c4c93d-42cd-46a5-bcb6-31aeca078460

import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

theorem ratio_sep_aux (n : ℕ) (hn : 2 ≤ n) (a a' : ℤ) (b b' : ℕ)
    (hb : 1 ≤ b) (hb' : 1 ≤ b') (hbn : b ≤ n - 1) (hbn' : b' ≤ n - 1)
    (hne : (a : ℝ) / b ≠ (a' : ℝ) / b') :
    1 / ((n : ℝ) - 1) ^ 2 ≤ |(a : ℝ) / b - (a' : ℝ) / b'| := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hbR' : (1 : ℝ) ≤ b' := by exact_mod_cast hb'
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hbnR : (b : ℝ) ≤ (n : ℝ) - 1 := by rw [← hn1]; exact_mod_cast hbn
  have hbnR' : (b' : ℝ) ≤ (n : ℝ) - 1 := by rw [← hn1]; exact_mod_cast hbn'
  have hdiff : (a : ℝ) / b - (a' : ℝ) / b' = ((a * b' - a' * b : ℤ) : ℝ) / ((b : ℝ) * b') := by
    push_cast; field_simp
  have hz : a * b' - a' * b ≠ 0 := by
    intro h
    apply hne
    have : ((a * b' - a' * b : ℤ) : ℝ) = 0 := by exact_mod_cast h
    rw [div_eq_div_iff (by positivity) (by positivity)]
    push_cast at this; linarith
  have h1 : (1 : ℝ) ≤ |((a * b' - a' * b : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz
  rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (b : ℝ) * b')]
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  have : (b : ℝ) * b' ≤ ((n : ℝ) - 1) ^ 2 := by nlinarith
  nlinarith

theorem solution (n : ℕ) (hn : 2 ≤ n) :
    -- distinct ratios with denominators at most n - 1 are 1/(n-1)^2 apart
    (∀ (a a' : ℤ) (b b' : ℕ), 1 ≤ b → 1 ≤ b' → b ≤ n - 1 → b' ≤ n - 1 →
      (a : ℝ) / b ≠ (a' : ℝ) / b' →
      1 / ((n : ℝ) - 1) ^ 2 ≤ |(a : ℝ) / b - (a' : ℝ) / b'|) ∧
    -- an interval of width below n^{-3} contains at most one such ratio
    (∀ (lo hi : ℝ), hi - lo < 1 / (n : ℝ) ^ 3 →
      ∀ (a a' : ℤ) (b b' : ℕ), 1 ≤ b → 1 ≤ b' → b ≤ n - 1 → b' ≤ n - 1 →
      lo ≤ (a : ℝ) / b → (a : ℝ) / b ≤ hi → lo ≤ (a' : ℝ) / b' → (a' : ℝ) / b' ≤ hi →
      (a : ℝ) / b = (a' : ℝ) / b') ∧
    -- a ratio between Γ - 1/(2n^2) and Γ (both with small denominators) equals Γ
    (∀ (a a' : ℤ) (b b' : ℕ), 1 ≤ b → 1 ≤ b' → b ≤ n - 1 → b' ≤ n - 1 →
      (a' : ℝ) / b' - 1 / (2 * (n : ℝ) ^ 2) < (a : ℝ) / b → (a : ℝ) / b ≤ (a' : ℝ) / b' →
      (a : ℝ) / b = (a' : ℝ) / b') := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hgap : 1 / (n : ℝ) ^ 3 < 1 / ((n : ℝ) - 1) ^ 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by nlinarith)]
    nlinarith
  have hgap2 : 1 / (2 * (n : ℝ) ^ 2) < 1 / ((n : ℝ) - 1) ^ 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by nlinarith)]
    nlinarith
  refine ⟨fun a a' b b' h1 h2 h3 h4 hne => ratio_sep_aux n hn a a' b b' h1 h2 h3 h4 hne, ?_, ?_⟩
  · intro lo hi hw a a' b b' h1 h2 h3 h4 l1 u1 l2 u2
    by_contra hne
    have := ratio_sep_aux n hn a a' b b' h1 h2 h3 h4 hne
    have : |(a : ℝ) / b - (a' : ℝ) / b'| ≤ hi - lo := by
      rw [abs_le]; constructor <;> linarith
    linarith
  · intro a a' b b' h1 h2 h3 h4 hlt hle
    by_contra hne
    have := ratio_sep_aux n hn a a' b b' h1 h2 h3 h4 hne
    have : |(a : ℝ) / b - (a' : ℝ) / b'| < 1 / (2 * (n : ℝ) ^ 2) := by
      rw [abs_lt]; constructor <;> linarith
    linarith

-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Cor42.budget_doubling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:48:14.566061+00:00
-- url     : https://prove2.me/submissions/0ce34102-d719-4579-8aa7-e68d43960e9d

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Archimedean.Basic

set_option autoImplicit false

theorem solution {X : Type} (f b : X → ℝ) (lam R L p : ℝ) (M n : ℕ)
    (hb : ∀ x, 0 ≤ b x) (hR : 1 ≤ R) (hratio : ∀ x, lam * b x ≤ R * f x)
    (hL : 0 < L) (hLl : L ≤ lam) (hp : 2 * R ≤ p) :
    (∀ x, (2 * L / p) * b x ≤ f x) ∧
    ∃ j : ℕ, 2 * R ≤ (2:ℝ) ^ j ∧ (∀ i < j, (2:ℝ) ^ i < 2 * R) ∧ (2:ℝ) ^ j < 4 * R ∧
      ((Finset.range (j + 1)).sum fun i => (M : ℝ) + n * (2:ℝ) ^ i) ≤
        (Real.logb 2 R + 3) * M + 8 * n * R := by
  have hR0 : 0 < R := by linarith
  have hp0 : 0 < p := by linarith
  refine ⟨fun x => ?_, ?_⟩
  · have h1 : 2 * L / p * b x ≤ lam / R * b x := by
      apply mul_le_mul_of_nonneg_right _ (hb x)
      rw [div_le_div_iff₀ hp0 hR0]
      nlinarith
    have h2 : lam / R * b x ≤ f x := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hR0]; linarith [hratio x]
    linarith
  · have hex : ∃ j : ℕ, 2 * R ≤ (2:ℝ) ^ j := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 * R) (by norm_num : (1:ℝ) < 2)
      exact ⟨j, hj.le⟩
    classical
    let j := Nat.find hex
    have hj : 2 * R ≤ (2:ℝ) ^ j := Nat.find_spec hex
    have hmin : ∀ i < j, (2:ℝ) ^ i < 2 * R := fun i hi => by
      have := Nat.find_min hex hi; push Not at this; exact this
    have hj1 : 1 ≤ j := by
      by_contra h
      have : j = 0 := by omega
      have h0 := hj; rw [this] at h0; norm_num at h0; linarith
    have hprev : (2:ℝ) ^ (j - 1) < 2 * R := hmin (j - 1) (by omega)
    have hjeq : (2:ℝ) ^ j = 2 * 2 ^ (j - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h4 : (2:ℝ) ^ j < 4 * R := by rw [hjeq]; linarith
    refine ⟨j, hj, hmin, h4, ?_⟩
    have hsum : ((Finset.range (j + 1)).sum fun i => (M : ℝ) + n * (2:ℝ) ^ i) =
        (j + 1) * M + n * ((2:ℝ) ^ (j + 1) - 1) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have : (Finset.range (j + 1)).sum (fun i => (2:ℝ) ^ i) = 2 ^ (j + 1) - 1 := by
        have := geom_sum_eq (by norm_num : (2:ℝ) ≠ 1) (j + 1)
        rw [this]; norm_num
      rw [this]; simp
    rw [hsum]
    have hlog : ((j : ℝ) + 1) ≤ Real.logb 2 R + 3 := by
      have hl : Real.logb 2 ((2:ℝ) ^ (j - 1)) < Real.logb 2 (2 * R) :=
        Real.logb_lt_logb (by norm_num) (by positivity) hprev
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), Real.logb_mul (by norm_num) hR0.ne',
        Real.logb_self_eq_one (by norm_num)] at hl
      have : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub hj1]; simp
      rw [this] at hl; linarith
    have hM : (0:ℝ) ≤ M := by positivity
    have hn : (0:ℝ) ≤ n := by positivity
    have h2 : (2:ℝ) ^ (j + 1) - 1 ≤ 8 * R := by rw [pow_succ]; linarith
    have := mul_le_mul_of_nonneg_right hlog hM
    have := mul_le_mul_of_nonneg_left h2 hn
    nlinarith

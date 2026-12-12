-- Prove2me | solution 1 for SymBoolFunc.choose_mul_pow_le_at_mode
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:04.429967+00:00
-- url     : https://prove2.me/submissions/e8d7f58f-acdb-4c5b-b34d-f73281e18ae0

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights

section

namespace SymBoolFunc

open Polynomial Finset

/-- The binomial terms `C(n,k) q^k` with `q = t/(n-t)` peak at `k = t`. -/
theorem choose_mul_pow_le_at_mode__sol {n t : ℕ} (htn : t < n) (k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℝ) * ((t : ℝ) / (n - t)) ^ k ≤ n.choose t * ((t : ℝ) / (n - t)) ^ t := by
  set q : ℝ := (t : ℝ) / (n - t) with hq
  have hnt : (0 : ℝ) < n - t := by
    have : (t : ℝ) < n := by exact_mod_cast htn
    linarith
  have hq0 : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) hnt.le
  set a : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) * q ^ k with ha
  -- ratio formula: `a(k+1) (k+1) (n-t) = a k (n-k) t`
  have hstep : ∀ k, k < n →
      a (k + 1) * ((k + 1 : ℝ) * (n - t)) = a k * ((n - k : ℝ) * t) := by
    intro k hk
    have hc : (n.choose (k + 1) : ℝ) * (k + 1) = n.choose k * (n - k : ℝ) := by
      have := Nat.choose_succ_right_eq n k
      have h' : ((n.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((n.choose k * (n - k) : ℕ) : ℝ) := by
        rw [this]
      push_cast [Nat.cast_sub hk.le] at h'
      exact h'
    have hqt : q * (n - t) = t := by rw [hq]; field_simp
    simp only [ha, pow_succ]
    calc (n.choose (k + 1) : ℝ) * (q ^ k * q) * ((k + 1 : ℝ) * (n - t))
        = ((n.choose (k + 1) : ℝ) * (k + 1)) * q ^ k * (q * (n - t)) := by ring
      _ = (n.choose k * (n - k : ℝ)) * q ^ k * t := by rw [hc, hqt]
      _ = _ := by ring
  have hup : ∀ k, k < t → a k ≤ a (k + 1) := by
    intro k hk
    have h := hstep k (hk.trans htn)
    have hpos : 0 < (k + 1 : ℝ) * (n - t) := by positivity
    have hle : (k + 1 : ℝ) * (n - t) ≤ (n - k : ℝ) * t := by
      have : (k : ℝ) + 1 ≤ t := by exact_mod_cast hk
      have hkt : (k : ℝ) ≤ t := by linarith
      nlinarith
    have ha0 : 0 ≤ a k := by positivity
    nlinarith
  have hdown : ∀ k, t ≤ k → k < n → a (k + 1) ≤ a k := by
    intro k hk hkn
    have h := hstep k hkn
    have hpos : 0 < (k + 1 : ℝ) * (n - t) := by positivity
    have hle : (n - k : ℝ) * t ≤ (k + 1 : ℝ) * (n - t) := by
      have : (t : ℝ) ≤ k := by exact_mod_cast hk
      have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
      nlinarith
    have ha0 : 0 ≤ a (k + 1) := by positivity
    have ha1 : 0 ≤ a k := by positivity
    by_contra hc
    push Not at hc
    nlinarith
  have hclimb : ∀ j, j ≤ t → a (t - j) ≤ a t := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := hup (t - (j + 1)) (by omega)
      have e : t - (j + 1) + 1 = t - j := by omega
      rw [e] at h1
      exact h1.trans (ih (by omega))
  have hdesc : ∀ j, t + j ≤ n → a (t + j) ≤ a t := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := hdown (t + j) (by omega) (by omega)
      rw [← add_assoc]
      exact h1.trans (ih (by omega))
  change a k ≤ a t
  rcases le_total k t with hkt | hkt
  · have := hclimb (t - k) (by omega); rwa [Nat.sub_sub_self hkt] at this
  · have := hdesc (k - t) (by omega); rwa [Nat.add_sub_cancel' hkt] at this

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.choose_mul_pow_le_at_mode__sol := @SymBoolFunc.choose_mul_pow_le_at_mode__sol

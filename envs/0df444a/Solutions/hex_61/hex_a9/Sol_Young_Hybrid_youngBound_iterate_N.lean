-- Prove2me | solution 1 for Young.Hybrid.youngBound_iterate_N
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:51:21.869977+00:00
-- url     : https://prove2.me/submissions/57769cab-efbb-45a5-9936-06a2dc0733e7

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_d5.hex_b8.Thm_Young_Hybrid_card_primeBlock_mul_log_ge
import Theorems.hex_29.hex_bd.Thm_Young_Hybrid_mem_primeBlock
import Theorems.hex_2f.hex_d9.Thm_Young_Hybrid_youngBound_of_mul_prime
import Mathlib

/-!
# Iterating Lemmas 2.1 and 2.2

With the primes of `(P, 8P]` not dividing `k` (`primeBlock`), `m` applications of Lemma 2.1
(resp. 2.2) give `Δ(Q, k, T, N) ≤ 4^m sup Δ(Q, k, T, N')` over `N' ∈ [N P^m, N (8P)^m]`
(resp. `Δ(Q, k, T, N) ≤ 4^m sup Δ(Q', k, T, N)` over `Q' ∈ [Q P^m, Q (8P)^m]`), provided
`P ≥ 2^20` is large compared with `log k`, `log Q` and `log N` (`youngBound_iterate_N`,
`youngBound_iterate_Q`).
-/

open Finset

namespace Young.Hybrid

variable {Θ : ThetaSel}

theorem primeBlock_facts {P : ℝ} (hP : 2 ^ 20 ≤ P) {k : ℕ} (hk : 1 ≤ k) {L : ℝ}
    (hL : 2 * L + 1 ≤ (P - Real.log k) / 2) (hL0 : 0 ≤ L) :
    (primeBlock P k).Nonempty ∧ 2 * L ≤ (primeBlock P k).card * Real.log P := by
  have h := card_primeBlock_mul_log_ge hP hk
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  refine ⟨?_, by linarith⟩
  rw [← card_pos]
  by_contra h0
  push Not at h0
  have : (primeBlock P k).card = 0 := by omega
  rw [this] at h
  simp at h
  linarith





end Young.Hybrid



open Finset
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

/-- `m` applications of Lemma 2.1. -/
theorem solution {Q T P D : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hP : 2 ^ 20 ≤ P) (hD : 0 ≤ D) (m : ℕ) :
    ∀ N : ℝ, 1 ≤ N →
      2 * (Real.log Q + 2 * Real.log (N * (8 * P) ^ m)) + 1 ≤ (P - Real.log k) / 2 →
      (∀ N', N * P ^ m ≤ N' → N' ≤ N * (8 * P) ^ m → YoungBound Θ Q k T N' D) →
      YoungBound Θ Q k T N (4 ^ m * D) := by
  have hP0 : 0 < P := by linarith
  have hP1 : 1 < P := by linarith
  induction m with
  | zero =>
    intro N hN _ h
    simpa using h N (by simp) (by simp)
  | succ m ih =>
    intro N hN hcard h
    have hlogQ := Real.log_nonneg hQ
    have hpow : 1 ≤ (8 * P) ^ m := one_le_pow₀ (by linarith)
    have hlogN : Real.log N ≤ Real.log (N * (8 * P) ^ (m + 1)) :=
      Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith)
        (one_le_pow₀ (by linarith)))
    have hlogN0 := Real.log_nonneg hN
    obtain ⟨hne, hc⟩ := primeBlock_facts hP hk (L := Real.log Q + 2 * Real.log N)
      (by linarith) (by linarith)
    rw [pow_succ', mul_assoc]
    refine youngBound_of_mul_prime hQ hk hT hN hP1 (primeBlock P k) hne
      (fun p hp ↦ (mem_primeBlock hP0.le hp).1) (fun p hp ↦ (mem_primeBlock hP0.le hp).2.1)
      (fun p hp ↦ (mem_primeBlock hP0.le hp).2.2.1.le) (by linarith) (by positivity)
      fun p hp ↦ ?_
    obtain ⟨-, -, hPp, hp8⟩ := mem_primeBlock hP0.le hp
    have hp1 : (1 : ℝ) ≤ p := by linarith
    refine ih (N * p) (by nlinarith) ?_ fun N' h1 h2 ↦ h N' ?_ ?_
    · refine le_trans ?_ hcard
      have : Real.log (N * p * (8 * P) ^ m) ≤ Real.log (N * (8 * P) ^ (m + 1)) := by
        refine Real.log_le_log (by positivity) ?_
        rw [pow_succ]
        have := mul_le_mul_of_nonneg_left hp8 (by linarith : 0 ≤ N)
        nlinarith [pow_pos (by linarith : (0 : ℝ) < 8 * P) m]
      linarith
    · refine le_trans ?_ h1
      rw [pow_succ]
      have : N * P ≤ N * p := mul_le_mul_of_nonneg_left hPp.le (by linarith)
      nlinarith [pow_pos hP0 m]
    · refine h2.trans ?_
      rw [pow_succ]
      have : N * p ≤ N * (8 * P) := mul_le_mul_of_nonneg_left hp8 (by linarith)
      nlinarith [pow_pos (by linarith : (0 : ℝ) < 8 * P) m]

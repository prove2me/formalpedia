-- Prove2me | solution 1 for RobustLindbladLearn.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T22:03:02.368015+00:00
-- url     : https://prove2.me/submissions/4b1bb4a4-1a44-4608-a8a5-b7ae6dc50cf1

import Mathlib
import Definitions.hex_05.hex_1f.Def_RobustLindbladLearn_Basic

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical
/-- The constants `C_m = 1 + Σ_{t=1}^{m} 3^t C_{m-t}`. -/
noncomputable def rl34C : ℕ → ℝ
  | 0 => 1
  | m + 1 => 1 + ∑ t ∈ Finset.range (m + 1), (3 : ℝ) ^ (t + 1) * rl34C (m - t)
decreasing_by omega

theorem rl34C_pos (m : ℕ) : 0 < rl34C m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simp [rl34C]
    | succ m =>
      rw [rl34C]
      have : 0 ≤ ∑ t ∈ Finset.range (m + 1), (3 : ℝ) ^ (t + 1) * rl34C (m - t) :=
        Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) (ih _ (by omega)).le
      linarith

theorem rl34C_rec (m : ℕ) :
    1 + ∑ t ∈ Finset.Icc 1 m, (3 : ℝ) ^ t * rl34C (m - t) ≤ rl34C m := by
  cases m with
  | zero => simp [rl34C]
  | succ m =>
    rw [rl34C]
    have : ∑ t ∈ Finset.Icc 1 (m + 1), (3 : ℝ) ^ t * rl34C (m + 1 - t) =
        ∑ t ∈ Finset.range (m + 1), (3 : ℝ) ^ (t + 1) * rl34C (m - t) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr (by simp) fun t ht => ?_
      rw [Finset.mem_range] at ht
      congr 2 <;> [ring; omega]
    rw [this]

theorem rl34_main (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ → ℝ, ∀ (n : ℕ), 1 ≤ n → ∀ (εL : ℝ) (e : ℕ → ℝ),
      (∀ s ∈ Finset.Icc 1 k, 0 ≤ e s) →
      (∀ s ∈ Finset.Icc 1 k, e s ≤ εL + ∑ t ∈ Finset.Icc 1 (k - s),
        (Nat.choose (n - s) t : ℝ) * 3 ^ t * e (s + t)) →
      ∀ s ∈ Finset.Icc 1 k, e s ≤ C (k - s) * (n : ℝ) ^ (k - s) * εL := by
  refine ⟨rl34C, fun n hn εL e he hrec => ?_⟩
  have hkmem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.2 ⟨hk, le_rfl⟩
  have hε : 0 ≤ εL := by
    have h1 := hrec k hkmem
    simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty,
      add_zero] at h1
    exact le_trans (he k hkmem) h1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ∀ m, ∀ s ∈ Finset.Icc 1 k, k - s = m → e s ≤ rl34C m * (n : ℝ) ^ m * εL := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro s hs hm
      have hs' := Finset.mem_Icc.1 hs
      refine le_trans (hrec s hs) ?_
      rw [hm]
      have hterm : ∀ t ∈ Finset.Icc 1 m, (Nat.choose (n - s) t : ℝ) * 3 ^ t * e (s + t) ≤
          (3 : ℝ) ^ t * rl34C (m - t) * ((n : ℝ) ^ m * εL) := by
        intro t ht
        have ht' := Finset.mem_Icc.1 ht
        have hst : s + t ∈ Finset.Icc 1 k := Finset.mem_Icc.2 ⟨by omega, by omega⟩
        have hb := ih (m - t) (by omega) (s + t) hst (by omega)
        have hch : (Nat.choose (n - s) t : ℝ) ≤ (n : ℝ) ^ t := by
          have h1 : Nat.choose (n - s) t ≤ (n - s) ^ t := Nat.choose_le_pow _ _
          have h2 : (n - s) ^ t ≤ n ^ t := Nat.pow_le_pow_left (Nat.sub_le _ _) _
          exact_mod_cast h1.trans h2
        have hpow : (n : ℝ) ^ t * (n : ℝ) ^ (m - t) = (n : ℝ) ^ m := by
          rw [← pow_add]; congr 1; omega
        calc (Nat.choose (n - s) t : ℝ) * 3 ^ t * e (s + t)
            ≤ (n : ℝ) ^ t * 3 ^ t * (rl34C (m - t) * (n : ℝ) ^ (m - t) * εL) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right hch (by positivity)) hb
                (he _ hst) (by positivity)
          _ = (3 : ℝ) ^ t * rl34C (m - t) * (((n : ℝ) ^ t * (n : ℝ) ^ (m - t)) * εL) := by ring
          _ = (3 : ℝ) ^ t * rl34C (m - t) * ((n : ℝ) ^ m * εL) := by rw [hpow]
      have hsum := Finset.sum_le_sum hterm
      rw [← Finset.sum_mul] at hsum
      have hrecC := rl34C_rec m
      have hnm : εL ≤ (n : ℝ) ^ m * εL :=
        le_mul_of_one_le_left hε (one_le_pow₀ hn1)
      have hpos : 0 ≤ (n : ℝ) ^ m * εL := by positivity
      calc εL + ∑ t ∈ Finset.Icc 1 m, (Nat.choose (n - s) t : ℝ) * 3 ^ t * e (s + t)
          ≤ (n : ℝ) ^ m * εL + (∑ t ∈ Finset.Icc 1 m, (3 : ℝ) ^ t * rl34C (m - t)) *
              ((n : ℝ) ^ m * εL) := add_le_add hnm hsum
        _ = (1 + ∑ t ∈ Finset.Icc 1 m, (3 : ℝ) ^ t * rl34C (m - t)) * ((n : ℝ) ^ m * εL) := by ring
        _ ≤ rl34C m * ((n : ℝ) ^ m * εL) := mul_le_mul_of_nonneg_right hrecC hpos
        _ = rl34C m * (n : ℝ) ^ m * εL := by ring
  exact fun s hs => key (k - s) s hs rfl

theorem solution (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ → ℝ, ∀ (n : ℕ), 1 ≤ n → ∀ (εL : ℝ) (e : ℕ → ℝ),
      (∀ s ∈ Finset.Icc 1 k, 0 ≤ e s) →
      (∀ s ∈ Finset.Icc 1 k, e s ≤ εL + ∑ t ∈ Finset.Icc 1 (k - s),
        (Nat.choose (n - s) t : ℝ) * 3 ^ t * e (s + t)) →
      ∀ s ∈ Finset.Icc 1 k, e s ≤ C (k - s) * (n : ℝ) ^ (k - s) * εL :=
  rl34_main k hk

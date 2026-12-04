-- Prove2me | solution 1 for LogStarBinPacking.eq_4_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T10:58:30.819898+00:00
-- url     : https://prove2.me/submissions/8644e680-36ad-4b41-988d-98ea42f98f77

import Mathlib
import Definitions.hex_66.hex_48.Def_PacketRouting_CongDil_Recurrences

open PacketRouting.CongDil

namespace LogStarBinPackingEq41

lemma iter_nonempty (x : ℝ) : ∃ k : ℕ, (Real.logb 2)^[k] x ≤ 1 := by
  have key : ∀ n : ℕ, ∀ x : ℝ, x ≤ n + 1 → ∃ k : ℕ, (Real.logb 2)^[k] x ≤ 1 := by
    intro n
    induction n with
    | zero => intro x hx; exact ⟨0, by simpa using hx⟩
    | succ n ih =>
      intro x hx
      by_cases h1 : x ≤ 1
      · exact ⟨0, by simpa using h1⟩
      push Not at h1
      have hle : Real.logb 2 x ≤ (n : ℝ) + 1 := by
        have h2 : Real.logb 2 x ≤ Real.logb 2 ((2:ℝ) ^ ((n:ℝ) + 1)) := by
          apply Real.logb_le_logb_of_le (by norm_num) (by linarith)
          have := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num)
            (p := (n:ℝ) + 1) (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith)
          push_cast at hx
          norm_num at this
          linarith
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h2
      obtain ⟨k, hk⟩ := ih _ hle
      exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
  obtain ⟨n, hn⟩ := exists_nat_ge x
  exact key n x (by linarith)

lemma ls_of_le (x : ℝ) (hx : x ≤ 1) : logStar x = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl (by simpa using hx))

lemma ls_of_gt (x : ℝ) (hx : 1 < x) : logStar x = logStar (Real.logb 2 x) + 1 := by
  unfold logStar
  apply le_antisymm
  · apply Nat.sInf_le
    show (Real.logb 2)^[_ + 1] x ≤ 1
    rw [Function.iterate_succ_apply]
    exact Nat.sInf_mem (iter_nonempty (Real.logb 2 x))
  · have hm : (Real.logb 2)^[sInf {n : ℕ | (Real.logb 2)^[n] x ≤ 1}] x ≤ 1 :=
      Nat.sInf_mem (iter_nonempty x)
    rcases h : sInf {n : ℕ | (Real.logb 2)^[n] x ≤ 1} with _ | m
    · rw [h] at hm; simp at hm; linarith
    · rw [h, Function.iterate_succ_apply] at hm
      have : sInf {n : ℕ | (Real.logb 2)^[n] (Real.logb 2 x) ≤ 1} ≤ m := Nat.sInf_le hm
      omega

lemma ls_mono : ∀ n : ℕ, ∀ x y : ℝ, x ≤ y → logStar y ≤ n → logStar x ≤ logStar y := by
  intro n
  induction n with
  | zero =>
    intro x y hxy hy
    by_cases h : y ≤ 1
    · rw [ls_of_le x (by linarith)]; exact Nat.zero_le _
    · rw [ls_of_gt y (by linarith)] at hy; omega
  | succ m ih =>
    intro x y hxy hy
    by_cases hx : x ≤ 1
    · rw [ls_of_le x hx]; exact Nat.zero_le _
    push Not at hx
    have hy1 : 1 < y := by linarith
    rw [ls_of_gt x hx, ls_of_gt y hy1]
    rw [ls_of_gt y hy1] at hy
    have := ih (Real.logb 2 x) (Real.logb 2 y)
      (Real.logb_le_logb_of_le (by norm_num) (by linarith) hxy) (by omega)
    omega

lemma mono {x y : ℝ} (h : x ≤ y) : logStar x ≤ logStar y := ls_mono _ x y h le_rfl

lemma ls_one_add (w : ℝ) (hw : 0 < w) : logStar (1 + w) ≤ 1 + logStar w := by
  rw [ls_of_gt (1 + w) (by linarith)]
  suffices logStar (Real.logb 2 (1 + w)) ≤ logStar w by omega
  by_cases h : w ≤ 1
  · rw [ls_of_le]
    · exact Nat.zero_le _
    · have : Real.logb 2 (1 + w) ≤ Real.logb 2 2 :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
      rwa [Real.logb_self_eq_one (by norm_num)] at this
  · push Not at h
    apply mono
    have h2 : Real.logb 2 (1 + w) ≤ Real.logb 2 ((2:ℝ) ^ w) := by
      apply Real.logb_le_logb_of_le (by norm_num) (by linarith)
      have := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) (p := w) h.le
      norm_num at this
      linarith
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h2

lemma ls_two_mul (w : ℝ) (hw : 0 < w) : logStar (2 * w) ≤ 1 + logStar w := by
  by_cases h : w ≤ 1
  · have h2 : logStar 2 = 1 := by
      rw [ls_of_gt 2 (by norm_num), Real.logb_self_eq_one (by norm_num), ls_of_le 1 le_rfl]
    have := mono (show 2 * w ≤ 2 by linarith)
    omega
  · push Not at h
    rw [ls_of_gt (2 * w) (by linarith), ls_of_gt w h,
      Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
    have := ls_one_add (Real.logb 2 w) (Real.logb_pos (by norm_num) h)
    omega

lemma ls_pow_two_mul (j : ℕ) (w : ℝ) (hw : 0 < w) :
    logStar ((2:ℝ) ^ j * w) ≤ j + logStar w := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_comm _ (2:ℝ), mul_assoc]
    have := ls_two_mul ((2:ℝ) ^ j * w) (by positivity)
    omega

end LogStarBinPackingEq41

open LogStarBinPackingEq41 in
theorem solution (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      (PacketRouting.CongDil.logStar (a * x ^ b) : ℝ) ≤
        (PacketRouting.CongDil.logStar x : ℝ) + C := by
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt a (by norm_num : (1:ℝ) < 2)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt b (by norm_num : (1:ℝ) < 2)
  refine ⟨i + j, 2, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hxc : 1 < x ^ ((2:ℝ) ^ j) := Real.one_lt_rpow (by linarith) (by positivity)
  have h1 : a * x ^ b ≤ (2:ℝ) ^ i * x ^ ((2:ℝ) ^ j) := by
    apply mul_le_mul hi.le _ (by positivity) (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hj.le
  have h2 := ls_pow_two_mul i (x ^ ((2:ℝ) ^ j)) (by positivity)
  have h3 : logStar (x ^ ((2:ℝ) ^ j)) ≤ j + logStar x := by
    rw [ls_of_gt _ hxc, Real.logb_rpow_eq_mul_logb_of_pos hx0, ls_of_gt x (by linarith)]
    have := ls_pow_two_mul j (Real.logb 2 x) (Real.logb_pos (by norm_num) (by linarith))
    omega
  have := mono h1
  have hn : logStar (a * x ^ b) ≤ i + j + logStar x := by omega
  have : ((logStar (a * x ^ b) : ℕ) : ℝ) ≤ ((i + j + logStar x : ℕ) : ℝ) := by exact_mod_cast hn
  push_cast at this
  linarith

-- Prove2me | solution 1 for FoundationsML.MultiClass.multiway_tree_growth_global_safety_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:14:13.675201+00:00
-- url     : https://prove2.me/submissions/c452cbf9-20f1-4e62-a872-ff6bd75b4ba7

import Mathlib

open Finset

theorem solution (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (s : ℝ) (hs : 0 < s) (k : ℕ) (hk : 3 ≤ k)
    -- the index along the remainder of the run, after the expansion of `m`
    (J : ℕ) (I u : ℕ → ℝ) (B : Finset ℕ) (hB : B ⊆ range J)
    (hBcard : s / 2 ≤ (B.card : ℝ)) (wl : ℝ) (hwl0 : 0 ≤ wl) (hu : ∀ j ∈ B, wl ≤ u j)
    (hdec : ∀ j < J, I (j + 1) ≤ I j - (if j ∈ B then γ * u j else 0)) (hIJ : 0 ≤ I J)
    -- the tree `T'` at the time `m` was expanded
    (n' : ℝ) (hn' : 0 < n') (wm : ℝ) (hwm : I 0 / n' ≤ wm) :
    let e : ℕ → ℝ := fun n => ∏ i ∈ range (n - 1), (1 - γ / (i + 1))
    -- acceptability of the `k`-way branch chosen at `m`
    n' < e k * s * γ / (2 * k) →
    wl ≤ e k * wm / k ∧ wl ≤ e (k - 1) * wm / (k - 1) := by
  intro e hacc
  have hfac : ∀ i : ℕ, 0 < 1 - γ / ((i : ℝ) + 1) := by
    intro i
    have : γ / ((i : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
    linarith
  have hepos : ∀ n, 0 < e n := fun n => prod_pos fun i _ => hfac i
  have hesucc : ∀ n, 1 ≤ n → e (n + 1) = (1 - γ / n) * e n := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [e, show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, prod_range_succ]
    push_cast; ring
  have hratio : e k / k < e (k - 1) / (k - 1 : ℕ) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega, hesucc (m + 1) (by omega)]
    have hp := hepos (m + 1)
    push_cast
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    have e2 : (1 - γ / ((m : ℝ) + 1)) * ((m : ℝ) + 1) = (m : ℝ) + 1 - γ := by field_simp
    nlinarith
  -- telescoping: the binary expansions remove at least `γ wl` each
  have htel : ∀ t ≤ J, I t + ∑ j ∈ B.filter (· < t), γ * wl ≤ I 0 := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := hdec t (by omega)
      have hsplit : ∑ j ∈ B.filter (· < t + 1), γ * wl =
          ∑ j ∈ B.filter (· < t), γ * wl + (if t ∈ B then γ * wl else 0) := by
        by_cases htB : t ∈ B
        · rw [if_pos htB]
          have : B.filter (· < t + 1) = insert t (B.filter (· < t)) := by
            ext j; simp only [mem_filter, mem_insert]; constructor
            · rintro ⟨hj, hjt⟩; rcases Nat.lt_succ_iff_lt_or_eq.1 hjt with h | h
              · exact Or.inr ⟨hj, h⟩
              · exact Or.inl h
            · rintro (rfl | ⟨hj, hjt⟩)
              · exact ⟨htB, by omega⟩
              · exact ⟨hj, by omega⟩
          rw [this, sum_insert (by simp), add_comm]
        · rw [if_neg htB, add_zero]
          congr 1; ext j; simp only [mem_filter]; constructor
          · rintro ⟨hj, hjt⟩; refine ⟨hj, ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hjt with h | h
            · exact h
            · exact absurd (h ▸ hj) htB
          · rintro ⟨hj, hjt⟩; exact ⟨hj, by omega⟩
      rw [hsplit]
      by_cases htB : t ∈ B
      · rw [if_pos htB] at h2 ⊢
        have := hu t htB
        nlinarith
      · rw [if_neg htB] at h2 ⊢; linarith
  have hfull := htel J le_rfl
  have hBf : B.filter (· < J) = B := by
    ext j; simp only [mem_filter, and_iff_left_iff_imp]
    intro hj; exact mem_range.1 (hB hj)
  rw [hBf, sum_const, nsmul_eq_mul] at hfull
  have hI0 : 0 ≤ I 0 := by
    have : 0 ≤ (B.card : ℝ) * (γ * wl) := by positivity
    linarith
  have hwm0 : 0 ≤ wm := le_trans (div_nonneg hI0 hn'.le) hwm
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  -- `γ wl s / 2 ≤ I 0`
  have hmain : γ * wl * s / 2 ≤ I 0 := by
    rcases le_or_gt 0 wl with hw | hw
    · have : γ * wl * (s / 2) ≤ γ * wl * B.card :=
        mul_le_mul_of_nonneg_left hBcard (mul_nonneg hγ0.le hw)
      nlinarith
    · have : γ * wl * s / 2 < 0 := by
        have := mul_neg_of_pos_of_neg hγ0 hw; nlinarith
      linarith
  have h1 : wl ≤ e k * wm / k := by
    rcases le_or_gt wl 0 with hw | hw
    · exact le_trans hw (by have := hepos k; positivity)
    have hacc' : 2 * k * n' < e k * s * γ := by
      rw [lt_div_iff₀ (by positivity)] at hacc; linarith
    -- `wl ≤ 2 I0 / (γ s) < e(k) I0 / (k n') ≤ e(k) wm / k`
    have hI0n : I 0 ≤ wm * n' := by rwa [div_le_iff₀ hn'] at hwm
    rw [le_div_iff₀ hk']
    have hpos : 0 < γ * s := mul_pos hγ0 hs
    have := hepos k
    have step1 : wl * (γ * s) ≤ 2 * I 0 := by linarith
    have step2 : wl * k * (2 * n') * (γ * s) ≤ e k * wm * (γ * s) * 2 * n' := by
      have : wl * k * (2 * n') * (γ * s) = wl * (γ * s) * (2 * k * n') := by ring
      rw [this]
      calc wl * (γ * s) * (2 * k * n') ≤ wl * (γ * s) * (e k * s * γ) :=
            mul_le_mul_of_nonneg_left hacc'.le (by positivity)
        _ ≤ 2 * I 0 * (e k * s * γ) := mul_le_mul_of_nonneg_right step1 (by positivity)
        _ ≤ 2 * (wm * n') * (e k * s * γ) := by gcongr
        _ = e k * wm * (γ * s) * 2 * n' := by ring
    have hpos2 : 0 < 2 * n' * (γ * s) := by positivity
    nlinarith
  refine ⟨h1, h1.trans ?_⟩
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have := hratio
  rw [hk1] at this
  rw [show e k * wm / k = e k / k * wm by ring, show e (k - 1) * wm / ((k : ℝ) - 1) =
    e (k - 1) / ((k : ℝ) - 1) * wm by ring]
  exact mul_le_mul_of_nonneg_right this.le hwm0

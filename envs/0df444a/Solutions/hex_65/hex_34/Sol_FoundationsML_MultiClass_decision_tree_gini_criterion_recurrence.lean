-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_gini_criterion_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:46:15.136167+00:00
-- url     : https://prove2.me/submissions/b1d95cf8-fa09-4e7f-9d82-f415813c997f

import Mathlib

theorem solution (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (G : ℕ → ℝ)
    (hG0 : ∀ t, 0 ≤ G t) (hG1 : G 1 ≤ 1)
    (hrec : ∀ t : ℕ, 1 ≤ t → G (t + 1) ≤ G t - γ ^ 2 * G t ^ 3 / (128 * t)) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℕ, 1 ≤ t → (2 : ℝ) ^ (93 / (γ ^ 2 * ε ^ 2)) ≤ (t : ℝ) →
      G t ≤ ε := by
  have hγ2 : 0 < γ ^ 2 := by positivity
  have hγ2le : γ ^ 2 ≤ 1 := by nlinarith
  -- monotone: G (n+1) ≤ 1
  have hle1 : ∀ n : ℕ, G (n + 1) ≤ 1 := by
    intro n
    induction n with
    | zero => simpa using hG1
    | succ n ih =>
      have h := hrec (n + 1) (by omega)
      have : 0 ≤ γ ^ 2 * G (n + 1) ^ 3 / (128 * ((n + 1 : ℕ) : ℝ)) := by
        have := hG0 (n + 1); positivity
      linarith
  -- key invariant
  have hinv : ∀ n : ℕ, G (n + 1) = 0 ∨ (0 < G (n + 1) ∧
      1 + γ ^ 2 / 64 * ∑ i ∈ Finset.range n, (1 / ((i:ℝ) + 1)) ≤ 1 / G (n + 1) ^ 2) := by
    intro n
    induction n with
    | zero =>
      rcases eq_or_lt_of_le (hG0 1) with h | h
      · left; simpa using h.symm
      · right; refine ⟨by simpa using h, ?_⟩
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
        rw [le_div_iff₀ (by simpa using pow_pos h 2)]
        have := hG1; have := h.le
        simp only [zero_add] at *
        nlinarith
    | succ n ih =>
      have hrecn := hrec (n + 1) (by omega)
      set x := G (n + 1) with hx
      set y := G (n + 1 + 1) with hy
      have hy0 : 0 ≤ y := hG0 _
      rcases ih with h0 | ⟨hxpos, hbound⟩
      · left
        have : y ≤ 0 := by rw [h0] at hrecn; simpa using hrecn
        linarith
      · rcases eq_or_lt_of_le hy0 with hy' | hypos
        · left; exact hy'.symm
        right
        refine ⟨hypos, ?_⟩
        have hx1 : x ≤ 1 := hle1 n
        set N : ℝ := ((n + 1 : ℕ) : ℝ) with hN
        have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Nat.le_add_left 1 n
        set s : ℝ := γ ^ 2 * x ^ 2 / (128 * N) with hs
        have hs0 : 0 ≤ s := by positivity
        have hs1 : s ≤ 1 / 128 := by
          rw [hs, div_le_iff₀ (by positivity)]
          have : x ^ 2 ≤ 1 := by nlinarith
          have : γ ^ 2 * x ^ 2 ≤ 1 := by nlinarith
          nlinarith
        have hyx : y ≤ x * (1 - s) := by
          have e : x - γ ^ 2 * x ^ 3 / (128 * N) = x * (1 - s) := by
            rw [hs]; field_simp
          rw [← e]; exact hrecn
        -- 1/y^2 ≥ (1+2s)/x^2
        have h1s : 0 < 1 - s := by linarith
        have hy2 : y ^ 2 ≤ x ^ 2 * (1 - s) ^ 2 := by
          have := mul_le_mul hyx hyx hy0 (by positivity)
          nlinarith
        have hkey : (1 + 2 * s) / x ^ 2 ≤ 1 / y ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hpoly : (1 - s) ^ 2 * (1 + 2 * s) ≤ 1 := by
            have h3 := mul_nonneg (sq_nonneg s) (show 0 ≤ 3 - 2 * s by linarith)
            have e : (1 - s) ^ 2 * (1 + 2 * s) = 1 - s ^ 2 * (3 - 2 * s) := by ring
            rw [e]; linarith
          have hx2 : 0 < x ^ 2 := by positivity
          calc (1 + 2 * s) * y ^ 2 ≤ (1 + 2 * s) * (x ^ 2 * (1 - s) ^ 2) :=
                mul_le_mul_of_nonneg_left hy2 (by linarith)
            _ = x ^ 2 * ((1 - s) ^ 2 * (1 + 2 * s)) := by ring
            _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hpoly hx2.le
            _ = 1 * x ^ 2 := by ring
        have hsplit : (1 + 2 * s) / x ^ 2 = 1 / x ^ 2 + γ ^ 2 / 64 * (1 / ((n:ℝ) + 1)) := by
          have hx2 : x ^ 2 ≠ 0 := by positivity
          rw [hs, hN]; push_cast; field_simp; ring
        rw [Finset.sum_range_succ]
        nlinarith
  intro ε hε hε1 t ht hthr
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  rcases hinv n with h0 | ⟨hpos, hbound⟩
  · rw [h0]; exact hε.le
  -- harmonic ≥ log
  have hH : Real.log ((n:ℝ) + 1) ≤ ∑ i ∈ Finset.range n, (1 / ((i:ℝ) + 1)) := by
    have := log_add_one_le_harmonic n
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
    push_cast at this
    simpa [one_div] using this
  -- log t ≥ 93 log 2 /(γ² ε²)
  have htpos : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlog : 93 / (γ ^ 2 * ε ^ 2) * Real.log 2 ≤ Real.log ((n:ℝ) + 1) := by
    have := Real.log_le_log (by positivity) hthr
    rw [Real.log_rpow (by norm_num)] at this
    push_cast at this; exact this
  have hlog2 : (0.69:ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  -- so 1/G² ≥ 1/ε²
  have hge : 1 / ε ^ 2 ≤ 1 / G (n + 1) ^ 2 := by
    have h1 : γ ^ 2 / 64 * (93 / (γ ^ 2 * ε ^ 2) * Real.log 2) ≤
        γ ^ 2 / 64 * ∑ i ∈ Finset.range n, (1 / ((i:ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (le_trans hlog hH) (by positivity)
    have e : γ ^ 2 / 64 * (93 / (γ ^ 2 * ε ^ 2) * Real.log 2) = 93 * Real.log 2 / 64 * (1 / ε ^ 2) := by
      field_simp
    have h2 : 1 / ε ^ 2 ≤ 93 * Real.log 2 / 64 * (1 / ε ^ 2) := by
      have : 0 < 1 / ε ^ 2 := by positivity
      have : (1:ℝ) ≤ 93 * Real.log 2 / 64 := by linarith
      nlinarith
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul] at hge
  exact (sq_le_sq₀ hpos.le hε.le).1 hge

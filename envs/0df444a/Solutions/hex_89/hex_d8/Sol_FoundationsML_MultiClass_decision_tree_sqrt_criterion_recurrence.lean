-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_sqrt_criterion_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:42:19.650054+00:00
-- url     : https://prove2.me/submissions/8d70f91f-8bcf-46e4-8397-a82bd40664df

import Mathlib

theorem solution (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (G : ℕ → ℝ)
    (hG0 : ∀ t, 0 ≤ G t) (hG1 : G 1 ≤ 1)
    (hrec : ∀ t : ℕ, 1 ≤ t → ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧
      G (t + 1) ≤ G t - (γ ^ 2 * (1 - 2 * q) ^ 2 * G t / (4 * t) + γ ^ 2 * (q * (1 - q)) * G t / t)) :
    (∀ t : ℕ, 1 ≤ t → G (t + 1) ≤ (1 - γ ^ 2 / (4 * t)) * G t) ∧
    (∀ t : ℕ, 1 ≤ t → G t ≤ (t : ℝ) ^ (-(γ ^ 2 / 4))) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℕ, 1 ≤ t → (1 / ε) ^ (4 / γ ^ 2) ≤ (t : ℝ) → G t ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℕ, 1 ≤ t → (1 / ε) ^ (32 / γ ^ 2) ≤ (t : ℝ) → G t ≤ ε) := by
  have hγ2 : 0 < γ ^ 2 := by positivity
  have hγ2le : γ ^ 2 ≤ 1 := by nlinarith
  -- Part 1: the case analysis of the source is an identity
  have step : ∀ t : ℕ, 1 ≤ t → G (t + 1) ≤ (1 - γ ^ 2 / (4 * t)) * G t := by
    intro t ht
    obtain ⟨q, _, _, hq⟩ := hrec t ht
    have htpos : (0:ℝ) < t := by exact_mod_cast ht
    have e : G t - (γ ^ 2 * (1 - 2 * q) ^ 2 * G t / (4 * t) + γ ^ 2 * (q * (1 - q)) * G t / t) =
        (1 - γ ^ 2 / (4 * t)) * G t := by
      field_simp; ring
    linarith
  refine ⟨step, ?_⟩
  -- Part 2: G (n+1) ≤ exp(-(γ²/4) * H_n)
  have hexp : ∀ n : ℕ, G (n + 1) ≤
      Real.exp (-(γ ^ 2 / 4) * ∑ i ∈ Finset.range n, (1 / ((i:ℝ) + 1))) := by
    intro n
    induction n with
    | zero => simp; exact hG1
    | succ n ih =>
      have h1 := step (n + 1) (by omega)
      have hf : 1 - γ ^ 2 / (4 * ((n + 1 : ℕ) : ℝ)) ≤ Real.exp (-(γ ^ 2 / 4) * (1 / ((n:ℝ) + 1))) := by
        have := Real.add_one_le_exp (-(γ ^ 2 / 4) * (1 / ((n:ℝ) + 1)))
        have e : 1 - γ ^ 2 / (4 * ((n + 1 : ℕ) : ℝ)) = -(γ ^ 2 / 4) * (1 / ((n:ℝ) + 1)) + 1 := by
          push_cast; field_simp; ring
        linarith
      have hf0 : 0 ≤ 1 - γ ^ 2 / (4 * ((n + 1 : ℕ) : ℝ)) := by
        have : γ ^ 2 / (4 * ((n + 1 : ℕ) : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (1:ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
          linarith
        linarith
      calc G (n + 1 + 1) ≤ (1 - γ ^ 2 / (4 * ((n + 1 : ℕ) : ℝ))) * G (n + 1) := h1
        _ ≤ Real.exp (-(γ ^ 2 / 4) * (1 / ((n:ℝ) + 1))) *
            Real.exp (-(γ ^ 2 / 4) * ∑ i ∈ Finset.range n, (1 / ((i:ℝ) + 1))) :=
          mul_le_mul hf ih (hG0 _) (Real.exp_pos _).le
        _ = Real.exp (-(γ ^ 2 / 4) * ∑ i ∈ Finset.range (n + 1), (1 / ((i:ℝ) + 1))) := by
          rw [← Real.exp_add, Finset.sum_range_succ]; ring_nf
  have hH : ∀ n : ℕ, Real.log ((n:ℝ) + 1) ≤ ∑ i ∈ Finset.range n, (1 / ((i:ℝ) + 1)) := by
    intro n
    have := log_add_one_le_harmonic n
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
    push_cast at this
    simpa [one_div] using this
  have hpow : ∀ t : ℕ, 1 ≤ t → G t ≤ (t : ℝ) ^ (-(γ ^ 2 / 4)) := by
    intro t ht
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
    have h1 := hexp n
    have h2 : Real.exp (-(γ ^ 2 / 4) * ∑ i ∈ Finset.range n, (1 / ((i:ℝ) + 1))) ≤
        Real.exp (-(γ ^ 2 / 4) * Real.log ((n:ℝ) + 1)) := by
      apply Real.exp_le_exp.2
      have := hH n
      have hc : 0 ≤ γ ^ 2 / 4 := by positivity
      nlinarith
    have h3 : Real.exp (-(γ ^ 2 / 4) * Real.log ((n:ℝ) + 1)) = (((n + 1 : ℕ) : ℝ)) ^ (-(γ ^ 2 / 4)) := by
      rw [Real.rpow_def_of_pos (by positivity)]; push_cast; ring_nf
    linarith
  refine ⟨hpow, ?_, ?_⟩
  · intro ε hε hε1 t ht hthr
    have htpos : (0:ℝ) < t := by exact_mod_cast ht
    have h1 := hpow t ht
    -- t^(γ²/4) ≥ 1/ε
    have h2 : 1 / ε ≤ (t : ℝ) ^ (γ ^ 2 / 4) := by
      have := Real.rpow_le_rpow (by positivity) hthr (show 0 ≤ γ ^ 2 / 4 by positivity)
      rw [← Real.rpow_mul (by positivity)] at this
      have e : 4 / γ ^ 2 * (γ ^ 2 / 4) = 1 := by field_simp
      rw [e, Real.rpow_one] at this; exact this
    have h3 : (t : ℝ) ^ (-(γ ^ 2 / 4)) ≤ ε := by
      rw [Real.rpow_neg htpos.le]
      rw [inv_le_comm₀ (by positivity) hε]
      rw [one_div] at h2; exact h2
    linarith
  · intro ε hε hε1 t ht hthr
    have htpos : (0:ℝ) < t := by exact_mod_cast ht
    have h1 := hpow t ht
    have h2 : 1 / ε ≤ (t : ℝ) ^ (γ ^ 2 / 4) := by
      have hge : (1:ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
      have hmono : (1 / ε) ^ (4 / γ ^ 2) ≤ (1 / ε) ^ (32 / γ ^ 2) :=
        Real.rpow_le_rpow_of_exponent_le hge (by
          apply div_le_div_of_nonneg_right (by norm_num) hγ2.le)
      have := Real.rpow_le_rpow (by positivity) (le_trans hmono hthr)
        (show 0 ≤ γ ^ 2 / 4 by positivity)
      rw [← Real.rpow_mul (by positivity)] at this
      have e : 4 / γ ^ 2 * (γ ^ 2 / 4) = 1 := by field_simp
      rw [e, Real.rpow_one] at this; exact this
    have h3 : (t : ℝ) ^ (-(γ ^ 2 / 4)) ≤ ε := by
      rw [Real.rpow_neg htpos.le]
      rw [inv_le_comm₀ (by positivity) hε]
      rw [one_div] at h2; exact h2
    linarith

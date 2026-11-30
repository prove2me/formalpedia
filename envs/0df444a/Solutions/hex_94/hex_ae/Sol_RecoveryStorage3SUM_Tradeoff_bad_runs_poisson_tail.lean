-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.bad_runs_poisson_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:47:58.435533+00:00
-- url     : https://prove2.me/submissions/929dffad-1596-482c-906b-2a9474d50d88

import Theorems.hex_90.hex_e3.Thm_RecoveryStorage3SUM_Tradeoff_many_bad_coords_count

set_option autoImplicit false

open RecoveryStorage3SUM.Tradeoff in
theorem solution {α : Type} [DecidableEq α] (J k : ℕ) (hk : k ≤ J) (S Bad : Finset α)
    (hS : 0 < S.card) :
    (((Fintype.piFinset (fun _ : Fin J => S)).filter
        (fun f => k ≤ (Finset.univ.filter (fun j => f j ∈ Bad)).card)).card : ℝ) /
        (S.card : ℝ) ^ J ≤ (J * ((Bad.card : ℝ) / S.card)) ^ k / (k.factorial : ℝ) := by
  have h := many_bad_coords_count J k S Bad
  have hS' : (0 : ℝ) < S.card := by exact_mod_cast hS
  have hch : ((J.choose k : ℕ) : ℝ) ≤ (J : ℝ) ^ k / (k.factorial : ℝ) := Nat.choose_le_pow_div k J
  have h2 : (((Fintype.piFinset (fun _ : Fin J => S)).filter
        (fun f => k ≤ (Finset.univ.filter (fun j => f j ∈ Bad)).card)).card : ℝ) ≤
      (J : ℝ) ^ k / (k.factorial : ℝ) * ((Bad.card : ℝ) ^ k * (S.card : ℝ) ^ (J - k)) := by
    have h3 : (((Fintype.piFinset (fun _ : Fin J => S)).filter
        (fun f => k ≤ (Finset.univ.filter (fun j => f j ∈ Bad)).card)).card : ℝ) ≤
        ((J.choose k : ℕ) : ℝ) * ((Bad.card : ℝ) ^ k * (S.card : ℝ) ^ (J - k)) := by
      exact_mod_cast h
    exact h3.trans (mul_le_mul_of_nonneg_right hch (by positivity))
  rw [div_le_iff₀ (by positivity)]
  refine h2.trans (le_of_eq ?_)
  obtain ⟨d, rfl⟩ : ∃ d, J = k + d := ⟨J - k, by omega⟩
  rw [show k + d - k = d by omega, pow_add, mul_pow, div_pow]
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hsk : (0 : ℝ) < (S.card : ℝ) ^ k := by positivity
  field_simp

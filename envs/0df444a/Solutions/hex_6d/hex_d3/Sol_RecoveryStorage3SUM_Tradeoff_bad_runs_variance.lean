-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.bad_runs_variance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:46:21.529626+00:00
-- url     : https://prove2.me/submissions/c7bfe261-c889-457e-ac49-b933a577134d

import Theorems.hex_ad.hex_d6.Thm_RecoveryStorage3SUM_Tradeoff_bad_runs_expectation
import Theorems.hex_b3.hex_bf.Thm_RecoveryStorage3SUM_Tradeoff_bad_runs_second_moment

set_option autoImplicit false

open RecoveryStorage3SUM.Tradeoff in
theorem solution {α : Type} [DecidableEq α] (J : ℕ) (hJ : 2 ≤ J) (S Bad : Finset α)
    (hB : Bad ⊆ S) (hS : 0 < S.card) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin J => S),
        (((Finset.univ.filter (fun j => f j ∈ Bad)).card : ℝ) -
          J * ((Bad.card : ℝ) / S.card)) ^ 2 =
      J * ((Bad.card : ℝ) / S.card) * (1 - (Bad.card : ℝ) / S.card) * (S.card : ℝ) ^ J := by
  have h1 := bad_runs_expectation J S Bad hB
  have h2 := bad_runs_second_moment J S Bad hB
  set P := Fintype.piFinset (fun _ : Fin J => S) with hP
  set X : (Fin J → α) → ℕ := fun f => (Finset.univ.filter (fun j => f j ∈ Bad)).card with hX
  have hcardP : P.card = S.card ^ J := by
    rw [hP, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hX2 : ∀ f, ((X f * (X f - 1) : ℕ) : ℝ) = (X f : ℝ) ^ 2 - X f := by
    intro f
    rcases Nat.eq_zero_or_pos (X f) with h | h
    · rw [h]; simp
    · rw [Nat.cast_mul, Nat.cast_sub h]; push_cast; ring
  have hsumX : ∑ f ∈ P, (X f : ℝ) = J * (Bad.card * (S.card : ℝ) ^ (J - 1)) := by
    have : ((∑ f ∈ P, X f : ℕ) : ℝ) = ((J * (Bad.card * S.card ^ (J - 1)) : ℕ) : ℝ) := by
      rw [h1]
    push_cast at this; exact this
  have hsumX2 : ∑ f ∈ P, ((X f : ℝ) ^ 2 - X f) =
      ((J : ℝ) * J - J) * ((Bad.card : ℝ) ^ 2 * (S.card : ℝ) ^ (J - 2)) := by
    have : ((∑ f ∈ P, X f * (X f - 1) : ℕ) : ℝ) =
        (((J * J - J) * (Bad.card ^ 2 * S.card ^ (J - 2)) : ℕ) : ℝ) := by rw [h2]
    rw [Nat.cast_sum] at this
    rw [Finset.sum_congr rfl (fun f _ => hX2 f)] at this
    rw [this]
    have hJJ : J ≤ J * J := Nat.le_mul_self J
    push_cast [Nat.cast_sub hJJ]
    ring
  have hexp : ∀ f, ((X f : ℝ) - J * ((Bad.card : ℝ) / S.card)) ^ 2 =
      ((X f : ℝ) ^ 2 - X f) + (1 - 2 * (J * ((Bad.card : ℝ) / S.card))) * X f +
        (J * ((Bad.card : ℝ) / S.card)) ^ 2 := fun f => by ring
  show ∑ f ∈ P, ((X f : ℝ) - J * ((Bad.card : ℝ) / S.card)) ^ 2 = _
  rw [Finset.sum_congr rfl (fun f _ => hexp f)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsumX2, hsumX,
    Finset.sum_const, hcardP, nsmul_eq_mul]
  obtain ⟨j, rfl⟩ : ∃ j, J = j + 2 := ⟨J - 2, by omega⟩
  have hs : (S.card : ℝ) ≠ 0 := by positivity
  simp only [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega]
  push_cast
  field_simp
  ring

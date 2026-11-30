-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.binomial_law_total
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:53:03.61025+00:00
-- url     : https://prove2.me/submissions/a28da0f6-4b9e-4991-90f9-46ea5a35ef81

import Theorems.hex_a2.hex_67.Thm_RecoveryStorage3SUM_Tradeoff_binomial_runs_count

set_option autoImplicit false

open RecoveryStorage3SUM.Tradeoff in
theorem solution {α : Type} [DecidableEq α] (J : ℕ) (S Bad : Finset α) (hB : Bad ⊆ S) :
    ∑ k ∈ Finset.range (J + 1), ((Fintype.piFinset (fun _ : Fin J => S)).filter
        (fun f => (Finset.univ.filter (fun j => f j ∈ Bad)).card = k)).card = S.card ^ J ∧
      ∑ k ∈ Finset.range (J + 1), J.choose k * (Bad.card ^ k * (S \ Bad).card ^ (J - k)) =
        S.card ^ J := by
  have hS : S.card = Bad.card + (S \ Bad).card := by
    rw [Finset.card_sdiff_of_subset hB]; have := Finset.card_le_card hB; omega
  have h2 : ∑ k ∈ Finset.range (J + 1), J.choose k * (Bad.card ^ k * (S \ Bad).card ^ (J - k)) =
      S.card ^ J := by
    rw [hS, add_pow]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Nat.cast_id]
    ring
  refine ⟨?_, h2⟩
  rw [← h2]
  exact Finset.sum_congr rfl (fun k _ => binomial_runs_count J k S Bad hB)

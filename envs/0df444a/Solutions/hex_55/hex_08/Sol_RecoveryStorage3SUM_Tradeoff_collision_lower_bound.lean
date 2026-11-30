-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.collision_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:42:49.022356+00:00
-- url     : https://prove2.me/submissions/cd4f5ad1-d686-462a-81f8-f963646709e4

import Mathlib

set_option autoImplicit false

theorem solution {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β) :
    (Fintype.card α : ℝ) ^ 2 ≤
      Fintype.card β * ∑ r : β, ((Finset.univ.filter (fun x => f x = r)).card : ℝ) ^ 2 := by
  have htot : ∑ r : β, ((Finset.univ.filter (fun x => f x = r)).card : ℝ) = Fintype.card α := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset α))
      (t := (Finset.univ : Finset β)) (f := f) (fun x _ => Finset.mem_univ _)
    rw [Finset.card_univ] at this
    exact_mod_cast this.symm
  rw [← htot]
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset β))
    (f := fun r => ((Finset.univ.filter (fun x => f x = r)).card : ℝ))
  simpa [Finset.card_univ] using this

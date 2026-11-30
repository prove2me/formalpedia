-- Prove2me | solution 1 for RoundedPotentials.Main.cut_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-29T15:00:02.070711+00:00
-- url     : https://prove2.me/submissions/89d73857-3145-4d35-a185-a5c975ac51ff

import Mathlib
import Definitions.hex_5b.hex_e6.Def_RoundedPotentials_Main_Certificate
open RoundedPotentials.Main
open scoped BigOperators

theorem solution {n : ℕ} (f : Assignment n) (S : Finset (Fin n)) :
    (∑ v ∈ S, excess f v) =
      (∑ u ∈ S, ∑ v ∈ Sᶜ, f u v) - (∑ u ∈ Sᶜ, ∑ v ∈ S, f u v) := by
  have h1 : ∀ v, (∑ u, f v u) = (∑ u ∈ S, f v u) + ∑ u ∈ Sᶜ, f v u := fun v =>
    (Finset.sum_add_sum_compl S _).symm
  have h2 : ∀ v, (∑ u, f u v) = (∑ u ∈ S, f u v) + ∑ u ∈ Sᶜ, f u v := fun v =>
    (Finset.sum_add_sum_compl S _).symm
  simp only [excess, h1, h2, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := S) (t := S) (f := fun v u => f u v),
    Finset.sum_comm (s := S) (t := Sᶜ) (f := fun v u => f u v)]
  ring


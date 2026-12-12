-- Prove2me | solution 1 for MindUploadingTheory.finite_channel_tv_contraction
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:53:30.496165+00:00
-- url     : https://prove2.me/submissions/0edb4c4e-d2a2-4648-8654-0d445ae6ee37

import Definitions.hex_3e.hex_b9.Def_MUT_HistoryLaws
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open MindUploadingTheory

theorem solution
    {X Y : Type} [Fintype X] [Fintype Y]
    (p q : X → ℝ) (K : X → Y → ℝ)
    (hp : IsFiniteLaw p) (hq : IsFiniteLaw q)
    (hK : ∀ x, IsFiniteLaw (K x)) :
    finiteTV (finiteChannelOutput p K) (finiteChannelOutput q K) ≤ finiteTV p q := by
  unfold finiteTV finiteChannelOutput
  apply div_le_div_of_nonneg_right _ zero_le_two
  calc
    _ ≤ ∑ y, ∑ x, |p x - q x| * K x y := by
      apply Finset.sum_le_sum
      intro y _
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro x _
      rw [← sub_mul, abs_mul, abs_of_nonneg ((hK x).1 y)]
    _ = ∑ x, |p x - q x| := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum, (hK x).2, mul_one]

-- Prove2me | solution 1 for AutobidInapprox.welfare_loss_le_inefficient_winners_welfare
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:05:44.336683+00:00
-- url     : https://prove2.me/submissions/10e11e56-c124-4961-8c45-c4600e57a65a

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_a5.hex_e0.Thm_AutobidInapprox_welfare_loss_le_inefficient_revenue

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.optAllocWelfare - I.welfare x ≤
      ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) := by
  refine (welfare_loss_le_inefficient_revenue I hv hNR m x heq).trans ?_
  obtain ⟨-, hx, -, -, hros, -⟩ := heq
  have hp0 : ∀ i j, 0 ≤ I.price m i j := fun i j =>
    le_trans ((Finset.le_fold_max 0).2 (Or.inl le_rfl)) (le_max_right _ _)
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hex
  · calc ∑ j, (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then x i j * I.price m i j else 0)
        ≤ ∑ j, x i j * I.price m i j := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (hx i j).1 (hp0 i j)
      _ ≤ ∑ j, x i j * I.val i j := hros i
  · push Not at hex
    refine le_of_eq (Finset.sum_eq_zero fun j _ => ?_)
    split_ifs with hlt
    · have : x i j = 0 := le_antisymm (not_lt.1 fun h => absurd hlt (not_lt.2 (hex j h)))
        (hx i j).1
      rw [this, zero_mul]
    · rfl

-- Prove2me | solution 1 for AutobidInapprox.welfare_loss_le_inefficient_competing_bids
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:03:18.599147+00:00
-- url     : https://prove2.me/submissions/32135dcc-d9bf-4622-90ac-9c1475d7b848

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_98.hex_fd.Thm_AutobidInapprox_welfare_loss_eq

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (hm : ∀ i, 1 ≤ m i)
    (x : N → S → ℝ) (hx : IsAllocation x) :
    I.optAllocWelfare - I.welfare x ≤
      ∑ i, ∑ j, (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.highestOther m i j else 0) := by
  rw [welfare_loss_eq I x hx, Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  set vb := Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) with hvb
  have hle : I.val i j ≤ vb := Finset.le_sup' (fun i' => I.val i' j) (Finset.mem_univ i)
  split_ifs with hlt
  · obtain ⟨i', -, hi'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i' => I.val i' j)
    have hne : i' ≠ i := by
      rintro rfl; rw [← hvb] at hi'; rw [hi'] at hlt; exact lt_irrefl _ hlt
    have hbid : I.bid m i' j ≤ I.highestOther m i j :=
      (Finset.le_fold_max (I.bid m i' j)).2
        (Or.inr ⟨i', Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩, le_rfl⟩)
    have hvi' : vb ≤ I.bid m i' j := by
      rw [← hvb] at hi'; rw [hi']; unfold Instance.bid
      nlinarith [hm i', hv i' j]
    exact mul_le_mul_of_nonneg_left (by linarith [hv i j]) (hx.1 i j).1
  · have : vb = I.val i j := le_antisymm (not_lt.1 hlt) hle
    rw [this, sub_self, mul_zero]

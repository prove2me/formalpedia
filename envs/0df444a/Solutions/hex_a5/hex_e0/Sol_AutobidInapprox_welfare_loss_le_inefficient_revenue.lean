-- Prove2me | solution 1 for AutobidInapprox.welfare_loss_le_inefficient_revenue
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:58:32.34319+00:00
-- url     : https://prove2.me/submissions/f95fe7ac-1216-46d4-a4aa-332563c5ec97

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_98.hex_fd.Thm_AutobidInapprox_welfare_loss_eq

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.optAllocWelfare - I.welfare x ≤
      ∑ i, ∑ j, (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.price m i j else 0) := by
  obtain ⟨hm, hx, -, hfull, -, -⟩ := heq
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j]; simp
  have hfull1 : ∀ j, ∑ i, x i j = 1 := by
    intro j
    rcases (hfull j).1.lt_or_eq with hlt | h1
    · exfalso
      obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => I.bid m i j)
        Finset.univ_nonempty
      have := ((hfull j).2 hlt i0 (fun i' => hi0 i' (Finset.mem_univ _))).1
      rw [heff] at this; exact lt_irrefl _ this
    · exact h1
  have halloc : IsAllocation x := ⟨hx, hfull1⟩
  rw [welfare_loss_eq I x halloc, Finset.sum_comm]
  have hho0 : ∀ i j, 0 ≤ I.highestOther m i j := fun i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have hprice : ∀ i j, I.price m i j = I.highestOther m i j := fun i j => by
    unfold Instance.price; rw [heff]; exact max_eq_right (hho0 i j)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  set vb := Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) with hvb
  have hle : I.val i j ≤ vb := Finset.le_sup' (fun i' => I.val i' j) (Finset.mem_univ i)
  split_ifs with hlt
  · obtain ⟨i', -, hi'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i' => I.val i' j)
    have hne : i' ≠ i := by
      rintro rfl; rw [← hvb] at hi'; rw [hi'] at hlt; exact lt_irrefl _ hlt
    have hbid : I.bid m i' j ≤ I.highestOther m i j :=
      (Finset.le_fold_max (I.bid m i' j)).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩, le_rfl⟩)
    have hvi' : vb ≤ I.bid m i' j := by
      rw [← hvb] at hi'; rw [hi']; unfold Instance.bid
      nlinarith [(hm i').1, hv i' j]
    rw [hprice]
    exact mul_le_mul_of_nonneg_left (by linarith [hv i j]) (hx i j).1
  · have : vb = I.val i j := le_antisymm (not_lt.1 hlt) hle
    rw [this, sub_self, mul_zero]

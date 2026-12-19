-- Prove2me | solution 1 for AutobidInapprox.welfare_loss_le_inefficient_winners_spread
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:26:29.72439+00:00
-- url     : https://prove2.me/submissions/c35249b0-1aa3-49a0-93d5-869bea5b9738

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_98.hex_fd.Thm_AutobidInapprox_welfare_loss_eq

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (κ : ℝ) (hκ1 : 1 ≤ κ)
    (hκ : ∀ i i', m i ≤ κ * m i') :
    κ * (I.optAllocWelfare - I.welfare x) ≤
      (κ - 1) * ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) := by
  obtain ⟨hm, hx, htop, hfull, hros, -⟩ := heq
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j]; simp
  have hho0 : ∀ i j, 0 ≤ I.highestOther m i j := fun i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have hprice : ∀ i j, I.price m i j = I.highestOther m i j := fun i j => by
    unfold Instance.price; rw [heff]; exact max_eq_right (hho0 i j)
  have hfull1 : ∀ j, ∑ i, x i j = 1 := by
    intro j
    rcases (hfull j).1.lt_or_eq with hlt | h1
    · exfalso
      obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => I.bid m i j)
        Finset.univ_nonempty
      have := ((hfull j).2 hlt i0 (fun i' => hi0 i' (Finset.mem_univ _))).1
      rw [heff] at this; exact lt_irrefl _ this
    · exact h1
  have hM0 : 0 ≤ κ - 1 := by linarith
  -- Step 1: charge the loss to (1 - 1/M) times the inefficient payments
  have hstep : κ * (I.optAllocWelfare - I.welfare x) ≤
      (κ - 1) * ∑ i, ∑ j, (if I.val i j <
          Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.price m i j else 0) := by
    rw [welfare_loss_eq I x ⟨hx, hfull1⟩, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    set vb := Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) with hvb
    have hle : I.val i j ≤ vb := Finset.le_sup' (fun i' => I.val i' j) (Finset.mem_univ i)
    split_ifs with hlt
    · rcases (hx i j).1.lt_or_eq with hpos | hz
      · obtain ⟨i', -, hi'⟩ :=
          Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i' => I.val i' j)
        rw [← hvb] at hi'
        have hne : i' ≠ i := by rintro rfl; rw [hi'] at hlt; exact lt_irrefl _ hlt
        have hbid : I.bid m i' j ≤ I.highestOther m i j :=
          (Finset.le_fold_max (I.bid m i' j)).2
            (Or.inr ⟨i', Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩, le_rfl⟩)
        have htopi := (htop i j hpos).1 i'
        unfold Instance.bid at hbid htopi
        have h1 : vb ≤ I.highestOther m i j := by
          rw [hi']; nlinarith [(hm i').1, hv i' j]
        have h2 : vb ≤ κ * I.val i j := by
          by_contra hcon
          push Not at hcon
          have hm' : 0 < m i' := by linarith [(hm i').1]
          have h3 : m i' * (κ * I.val i j) < m i' * vb := mul_lt_mul_of_pos_left hcon hm'
          have h4 : m i * I.val i j ≤ κ * m i' * I.val i j :=
            mul_le_mul_of_nonneg_right (hκ i i') (hv i j)
          rw [hi'] at h3
          nlinarith
        have key : κ * (vb - I.val i j) ≤ (κ - 1) * I.highestOther m i j := by
          nlinarith
        rw [hprice]
        calc κ * (x i j * (vb - I.val i j)) = x i j * (κ * (vb - I.val i j)) := by ring
          _ ≤ x i j * ((κ - 1) * I.highestOther m i j) :=
            mul_le_mul_of_nonneg_left key (hx i j).1
          _ = (κ - 1) * (x i j * I.highestOther m i j) := by ring
      · rw [← hz]; simp
    · have : vb = I.val i j := le_antisymm (not_lt.1 hlt) hle
      rw [this, sub_self, mul_zero, mul_zero, mul_zero]
  -- Step 2: the inefficient payments are at most the inefficient winners' welfare
  have hp0 : ∀ i j, 0 ≤ I.price m i j := fun i j => by rw [hprice]; exact hho0 i j
  have hW : ∑ i, ∑ j, (if I.val i j <
        Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
      then x i j * I.price m i j else 0) ≤
      ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) := by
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
  exact hstep.trans (mul_le_mul_of_nonneg_left hW hM0)

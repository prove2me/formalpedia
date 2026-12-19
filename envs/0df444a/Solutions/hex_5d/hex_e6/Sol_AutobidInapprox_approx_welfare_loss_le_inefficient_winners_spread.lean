-- Prove2me | solution 1 for AutobidInapprox.approx_welfare_loss_le_inefficient_winners_spread
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:59:27.811789+00:00
-- url     : https://prove2.me/submissions/504afd43-4e13-4ea7-a952-201bd3ddba90

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_98.hex_fd.Thm_AutobidInapprox_welfare_loss_eq

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (κ : ℝ)
    (hκ1 : 1 ≤ κ) (hκ : ∀ i i', m i ≤ κ * m i') :
    (1 - β) * κ * (I.optAllocWelfare - I.welfare x) ≤
      (κ - (1 - β)) * ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) := by
  obtain ⟨hm, hx, htop, hfull, hros, -⟩ := heq
  have hho0 : ∀ i j, 0 ≤ I.highestOther m i j := fun i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have h1β : 0 ≤ 1 - β := by linarith
  have hMβ : 0 ≤ κ - (1 - β) := by linarith
  -- Step 1: per-share charging
  have hstep : κ * (I.optAllocWelfare - I.welfare x) ≤
      (κ - (1 - β)) * ∑ i, ∑ j, (if I.val i j <
          Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.highestOther m i j else 0) := by
    rw [welfare_loss_eq I x ⟨hx, hfull⟩, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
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
        have htopi := htop i j hpos i'
        unfold Instance.bid at hbid htopi
        have h1 : vb ≤ I.highestOther m i j := by
          rw [hi']; nlinarith [(hm i').1, hv i' j]
        have h2 : (1 - β) * vb ≤ κ * I.val i j := by
          have hm' : 0 < m i' := by linarith [(hm i').1]
          have h4 : m i * I.val i j ≤ κ * m i' * I.val i j :=
            mul_le_mul_of_nonneg_right (hκ i i') (hv i j)
          rw [hi']
          by_contra hcon
          push Not at hcon
          have h3 : m i' * (κ * I.val i j) < m i' * ((1 - β) * I.val i' j) :=
            mul_lt_mul_of_pos_left hcon hm'
          nlinarith
        have key : κ * (vb - I.val i j) ≤ (κ - (1 - β)) * I.highestOther m i j := by
          nlinarith
        calc κ * (x i j * (vb - I.val i j)) = x i j * (κ * (vb - I.val i j)) := by ring
          _ ≤ x i j * ((κ - (1 - β)) * I.highestOther m i j) :=
            mul_le_mul_of_nonneg_left key (hx i j).1
          _ = (κ - (1 - β)) * (x i j * I.highestOther m i j) := by ring
      · rw [← hz]; simp
    · have : vb = I.val i j := le_antisymm (not_lt.1 hlt) hle
      rw [this, sub_self, mul_zero, mul_zero, mul_zero]
  -- Step 2: approximate RoS for the inefficient winners
  have hW : (1 - β) * ∑ i, ∑ j, (if I.val i j <
        Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
      then x i j * I.highestOther m i j else 0) ≤
      ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hex
    · calc (1 - β) * ∑ j, (if I.val i j <
              Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
            then x i j * I.highestOther m i j else 0)
          ≤ (1 - β) * ∑ j, x i j * I.highestOther m i j := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) h1β
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (hx i j).1 (hho0 i j)
        _ ≤ ∑ j, x i j * I.val i j := hros i
    · push Not at hex
      refine le_of_eq ?_
      rw [Finset.sum_eq_zero fun j _ => ?_, mul_zero]
      split_ifs with hlt
      · have : x i j = 0 := le_antisymm (not_lt.1 fun h => absurd hlt (not_lt.2 (hex j h)))
          (hx i j).1
        rw [this, zero_mul]
      · rfl
  calc (1 - β) * κ * (I.optAllocWelfare - I.welfare x)
      = (1 - β) * (κ * (I.optAllocWelfare - I.welfare x)) := by ring
    _ ≤ (1 - β) * ((κ - (1 - β)) * ∑ i, ∑ j, (if I.val i j <
          Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.highestOther m i j else 0)) := mul_le_mul_of_nonneg_left hstep h1β
    _ = (κ - (1 - β)) * ((1 - β) * ∑ i, ∑ j, (if I.val i j <
          Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.highestOther m i j else 0)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hW hMβ

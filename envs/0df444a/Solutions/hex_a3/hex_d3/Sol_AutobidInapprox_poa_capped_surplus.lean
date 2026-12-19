-- Prove2me | solution 1 for AutobidInapprox.poa_capped_surplus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:39:12.724303+00:00
-- url     : https://prove2.me/submissions/32d0384a-a7ed-4213-84bc-cafeb04fa327

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_71.hex_98.Thm_AutobidInapprox_welfare_loss_le_revenue

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.welfare x - I.revenue m x =
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ∧
    I.optAllocWelfare +
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      2 * I.welfare x := by
  have hloss := (welfare_loss_le_revenue I hv hNR m x heq).1
  have hbind := heq.2.2.2.2.2
  have h1 : I.welfare x - I.revenue m x =
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
    unfold Instance.welfare Instance.revenue
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hm
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · rw [hbind i hm, sub_self]
  exact ⟨h1, by linarith⟩

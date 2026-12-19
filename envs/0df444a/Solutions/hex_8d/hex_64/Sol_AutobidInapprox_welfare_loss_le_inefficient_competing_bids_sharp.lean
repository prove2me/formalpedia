-- Prove2me | solution 1 for AutobidInapprox.welfare_loss_le_inefficient_competing_bids_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:13:43.599043+00:00
-- url     : https://prove2.me/submissions/10ee5b6e-da11-4c6f-ac5b-cfac2b41a2af

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_14.hex_28.Thm_AutobidInapprox_welfare_loss_le_inefficient_revenue_sharp

noncomputable section
open Classical
open AutobidInapprox

theorem solution (M : ℝ) (hM1 : 1 < M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium m x ∧
      ∑ i, ∑ j, (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.highestOther m i j else 0) = 1 ∧
      I.optAllocWelfare - I.welfare x = 1 - 1 / M := by
  obtain ⟨I, m, x, hIM, hV, hNR, heq, hrev, hloss⟩ :=
    welfare_loss_le_inefficient_revenue_sharp M hM1
  refine ⟨I, m, x, hIM, hV, hNR, heq, ?_, hloss⟩
  have hp : ∀ i j, I.price m i j = I.highestOther m i j := by
    intro i j
    have he : I.effReserve i j = 0 := by
      simp [Instance.effReserve, hNR.1 j, hNR.2 i j]
    have hh : 0 ≤ I.highestOther m i j :=
      (Finset.le_fold_max _).2 (Or.inl le_rfl)
    unfold Instance.price
    rw [he, max_eq_right hh]
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_).trans hrev
  rw [hp]

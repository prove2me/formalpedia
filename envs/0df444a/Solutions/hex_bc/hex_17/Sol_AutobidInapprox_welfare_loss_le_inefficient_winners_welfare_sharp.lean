-- Prove2me | solution 1 for AutobidInapprox.welfare_loss_le_inefficient_winners_welfare_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:42:49.275308+00:00
-- url     : https://prove2.me/submissions/07e05ca8-0205-4930-a5e8-3cde05841624

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_69.hex_04.Thm_AutobidInapprox_welfare_loss_le_inefficient_winners_cap_tight

noncomputable section
open Classical
open AutobidInapprox

theorem solution (M : ℝ) (hM1 : 1 < M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium m x ∧
      ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) = 1 ∧
      I.optAllocWelfare - I.welfare x = 1 - 1 / M := by
  obtain ⟨I, m, x, hIM, hV, hNR, heq, hw, hopt, hkey⟩ :=
    welfare_loss_le_inefficient_winners_cap_tight M hM1.le
  refine ⟨I, m, x, hIM, hV, hNR, heq, ?_, by rw [hopt, hw]; ring⟩
  rw [hIM, hopt, hw] at hkey
  have hM0 : M ≠ 0 := by linarith
  have hM1' : M - 1 ≠ 0 := by linarith
  have h : M * (2 - 1 / M - 1) = M - 1 := by field_simp; ring
  rw [h] at hkey
  have := mul_left_cancel₀ hM1' (hkey.symm.trans (mul_one (M - 1)).symm)
  exact this

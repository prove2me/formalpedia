-- Prove2me | solution 1 for AutobidInapprox.welfare_loss_le_inefficient_winners_cap_reserves
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:58:23.669816+00:00
-- url     : https://prove2.me/submissions/31991201-4f4b-4667-a43d-821f2ff76315

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_ee.hex_bd.Thm_AutobidInapprox_welfare_loss_le_inefficient_winners_spread_reserves

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) (hfull : ∀ j, ∑ i, x i j = 1) :
    I.M * (I.optAllocWelfare - I.welfare x) ≤
      (I.M - 1) * ∑ i, (if ∃ j, 0 < x i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then ∑ j, x i j * I.val i j else 0) := by
  obtain i0 := Classical.arbitrary N
  have hM1 : 1 ≤ I.M := le_trans (heq.1 i0).1 (heq.1 i0).2
  refine welfare_loss_le_inefficient_winners_spread_reserves I hv m x heq hfull I.M hM1
    fun i i' => ?_
  have h1 := (heq.1 i).2
  have h2 := (heq.1 i').1
  nlinarith

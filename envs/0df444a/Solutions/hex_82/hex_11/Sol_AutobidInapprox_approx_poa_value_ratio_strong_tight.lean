-- Prove2me | solution 1 for AutobidInapprox.approx_poa_value_ratio_strong_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:28:43.33768+00:00
-- url     : https://prove2.me/submissions/f4c9c403-8082-44e5-8bb2-31c9473f86f3

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Theorems.hex_1a.hex_c2.Thm_AutobidInapprox_approx_welfare_loss_le_inefficient_winners_value_ratio_tight

noncomputable section
open Classical
open AutobidInapprox

theorem solution (M ρ β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hρ1 : 1 ≤ (1 - β) * ρ) (hρM : (1 - β) * ρ ≤ M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsApproxEquilibrium β m x ∧
      (∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) ∧ 0 < I.welfare x ∧
      (1 - β) * ρ * I.optAllocWelfare = ((2 - β) * ρ - 1) * I.welfare x := by
  obtain ⟨I, m, x, hIM, hV, hNR, heq, hvr, hW, hO, -⟩ :=
    approx_welfare_loss_le_inefficient_winners_value_ratio_tight M ρ β hβ0 hβ1 hρ1 hρM
  have h1b : 0 < 1 - β := by linarith
  have hρ0 : 0 < ρ := by nlinarith
  refine ⟨I, m, x, hIM, hV, hNR, heq, hvr, ?_, ?_⟩
  · rw [hW]; positivity
  · rw [hW, hO]; ring

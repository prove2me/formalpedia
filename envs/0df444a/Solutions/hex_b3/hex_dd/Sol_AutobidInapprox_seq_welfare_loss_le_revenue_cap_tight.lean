-- Prove2me | solution 1 for AutobidInapprox.seq_welfare_loss_le_revenue_cap_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:29:00.509741+00:00
-- url     : https://prove2.me/submissions/52115bc9-c637-4ea3-93e4-bd5b719cc4a8

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_81.hex_11.Thm_AutobidInapprox_opt_le_revenue_cap_capped_surplus_tight
import Theorems.hex_05.hex_10.Thm_AutobidInapprox_equilibrium_constant_seq

noncomputable section
open Classical
open AutobidInapprox

theorem solution (M : ℝ) (hM1 : 1 ≤ M) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T 0 m x ∧
      I.seqWelfare T x = 1 ∧ I.seqRevenue T m x = 1 ∧ I.optAllocWelfare = 2 - 1 / M ∧
      I.M * (I.optAllocWelfare - I.seqWelfare T x) = (I.M - 1) * I.seqRevenue T m x := by
  obtain ⟨I, m, x, hIM, hV, hNR, heq, hw, hr, hopt, -, -⟩ := opt_le_revenue_cap_capped_surplus_tight M hM1
  obtain ⟨hseq, hsr, hsw⟩ := equilibrium_constant_seq I hNR m x heq T hT 0 le_rfl
  have hM0 : M ≠ 0 := by linarith
  refine ⟨I, fun _ => m, fun _ => x, hIM, hV, hNR, hseq, hsw.trans hw,
    hsr.trans hr, hopt, ?_⟩
  rw [hopt, hsw, hw, hsr, hr, hIM]
  field_simp
  ring

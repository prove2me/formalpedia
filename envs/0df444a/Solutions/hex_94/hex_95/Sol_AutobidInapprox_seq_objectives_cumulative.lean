-- Prove2me | solution 1 for AutobidInapprox.seq_objectives_cumulative
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:28:04.155476+00:00
-- url     : https://prove2.me/submissions/c3e9fd48-f6da-4291-93af-ff0e440f74f8

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) :
    I.seqWelfare T x = (1 / (T : ℝ)) * ∑ i, I.cumValue x i T ∧
      I.seqRevenue T m x = (1 / (T : ℝ)) * ∑ i, I.cumPayment m x i T := by
  unfold Instance.seqWelfare Instance.seqRevenue Instance.cumValue Instance.cumPayment
  exact ⟨congrArg _ Finset.sum_comm, congrArg _ Finset.sum_comm⟩

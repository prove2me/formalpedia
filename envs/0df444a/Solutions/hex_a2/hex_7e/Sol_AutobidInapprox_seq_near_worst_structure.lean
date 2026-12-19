-- Prove2me | solution 1 for AutobidInapprox.seq_near_worst_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:11:53.802687+00:00
-- url     : https://prove2.me/submissions/bba20bc3-0789-41a9-86a3-c4776c8ee9e3

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_ba.hex_57.Thm_AutobidInapprox_seq_welfare_loss_le_revenue
import Theorems.hex_39.hex_d4.Thm_AutobidInapprox_seq_welfare_loss_le_overbidders_welfare

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) (ε : ℝ)
    (hnear : (2 - ε) * I.seqWelfare T x ≤ I.optAllocWelfare) :
    (1 - ε) * I.seqWelfare T x ≤ I.seqRevenue T m x ∧
    (1 - ε) * I.seqWelfare T x ≤
      ∑ i, (if ∃ t ∈ Finset.Icc 1 T, 1 < m t i
        then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j + β else 0) := by
  have h2 := seq_welfare_loss_le_overbidders_welfare I hv T β hβ m x hseq
  have h1 := seq_welfare_loss_le_revenue I hv T hseq.1 m x hseq.2.1
  exact ⟨by linarith, by linarith⟩

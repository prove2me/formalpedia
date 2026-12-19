-- Prove2me | solution 1 for AutobidInapprox.seq_poa_two_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:46:04.458958+00:00
-- url     : https://prove2.me/submissions/289940d3-bd84-49d0-ba76-3803c9f3562e

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_27.hex_2d.Thm_AutobidInapprox_poa_two_tight
import Theorems.hex_05.hex_10.Thm_AutobidInapprox_equilibrium_constant_seq

noncomputable section
open Classical
open AutobidInapprox

theorem solution (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T 0 m x ∧ I.seqWelfare T x = 1 + ε ∧
      I.optAllocWelfare = 2 := by
  obtain ⟨I, m, x, hV, hNR, heq, hw, hopt⟩ := poa_two_tight ε hε hε1
  obtain ⟨hseq, -, hsw⟩ := equilibrium_constant_seq I hNR m x heq T hT 0 le_rfl
  exact ⟨I, fun _ => m, fun _ => x, hV, hNR, hseq, hsw.trans hw, hopt⟩

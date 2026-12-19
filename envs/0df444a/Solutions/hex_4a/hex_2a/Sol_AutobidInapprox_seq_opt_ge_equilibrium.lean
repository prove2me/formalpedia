-- Prove2me | solution 1 for AutobidInapprox.seq_opt_ge_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:19:12.13334+00:00
-- url     : https://prove2.me/submissions/cb916918-7d71-4060-9455-adbefd309101

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_05.hex_10.Thm_AutobidInapprox_equilibrium_constant_seq
import Theorems.hex_ea.hex_9e.Thm_AutobidInapprox_seq_optima_attained

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) (T : ℕ) (hT : 1 ≤ T) (β : ℝ) (hβ : 0 ≤ β)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.revenue m x ≤ sSup {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x} ∧
      I.welfare x ≤ sSup {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x} := by
  obtain ⟨hs, hr, hw⟩ := equilibrium_constant_seq I hNR m x heq T hT β hβ
  obtain ⟨⟨m1, x1, _, hmax1⟩, _, ⟨m3, x3, _, hmax3⟩, _⟩ := seq_optima_attained I hV hNR T hT β hβ
  constructor
  · refine le_csSup ⟨_, by rintro _ ⟨m', x', h', rfl⟩; exact hmax1 m' x' h'⟩ ⟨_, _, hs, hr.symm⟩
  · refine le_csSup ⟨_, by rintro _ ⟨m', x', h', rfl⟩; exact hmax3 m' x' h'⟩ ⟨_, _, hs, hw.symm⟩

-- Prove2me | solution 1 for AutobidInapprox.seq_gap_needs_spread
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:03:50.820146+00:00
-- url     : https://prove2.me/submissions/7c0e5e63-21c5-4e6d-b746-a9005a039410

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_ed.hex_e1.Thm_AutobidInapprox_seq_poa_multiplier_spread

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) (ε : ℝ)
    (hε : 0 < ε)
    (hgap : (2 - ε) * I.seqWelfare T x + (1 - ε) * (Fintype.card N : ℝ) * β <
      I.optAllocWelfare) :
    ∃ t ∈ Finset.Icc 1 T, ∃ i i', m t i' < ε * m t i := by
  by_contra hcon
  push Not at hcon
  have hκ : ∀ t ∈ Finset.Icc 1 T, ∀ i i', m t i ≤ (1 / ε) * m t i' := by
    intro t ht i i'
    have h := hcon t ht i i'
    rw [one_div_mul_eq_div, le_div_iff₀ hε]
    linarith
  have key := seq_poa_multiplier_spread I hv T β m x hseq (1 / ε) hκ
  have e1 : ε * ((1 / ε) * I.optAllocWelfare) = I.optAllocWelfare := by field_simp
  have e2 : ε * ((2 * (1 / ε) - 1) * I.seqWelfare T x
      + (1 / ε - 1) * (Fintype.card N : ℝ) * β)
      = (2 - ε) * I.seqWelfare T x + (1 - ε) * (Fintype.card N : ℝ) * β := by
    field_simp
  have := mul_le_mul_of_nonneg_left key hε.le
  rw [e1, e2] at this
  linarith

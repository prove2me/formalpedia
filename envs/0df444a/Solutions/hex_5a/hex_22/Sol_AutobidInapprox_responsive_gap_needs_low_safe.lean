-- Prove2me | solution 1 for AutobidInapprox.responsive_gap_needs_low_safe
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:06:20.249321+00:00
-- url     : https://prove2.me/submissions/9ffe23ef-8da7-4e4f-8665-bdae548c84c7

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_e7.hex_70.Thm_AutobidInapprox_responsive_poa_safe_floor

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (α β μ : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (h : I.IsResponsive T α β μ m x) (ε : ℝ) (hε : 0 < ε)
    (hgap : (2 - ε) * I.seqWelfare T x + (1 - ε) * (Fintype.card N : ℝ) * β <
      I.optAllocWelfare) :
    ∃ i, I.msafe μ i < ε * I.M := by
  by_contra hcon
  push Not at hcon
  have hM : 1 ≤ I.M := by
    obtain ⟨hm, -⟩ := h.1.2.1 1 (Finset.mem_Icc.2 ⟨le_rfl, h.1.1⟩)
    exact le_trans (hm (Classical.arbitrary N)).1 (hm (Classical.arbitrary N)).2
  have hL : 0 < ε * I.M := mul_pos hε (by linarith)
  have key := responsive_poa_safe_floor I hv T α β μ m x h (ε * I.M) hL hcon
  have hM0 : 0 < I.M := by linarith
  have e : I.M * ((2 - ε) * I.seqWelfare T x + (1 - ε) * (Fintype.card N : ℝ) * β)
      = (2 * I.M - ε * I.M) * I.seqWelfare T x
        + (I.M - ε * I.M) * (Fintype.card N : ℝ) * β := by ring
  have := mul_lt_mul_of_pos_left hgap hM0
  linarith

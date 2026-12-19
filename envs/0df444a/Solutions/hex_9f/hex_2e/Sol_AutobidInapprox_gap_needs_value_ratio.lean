-- Prove2me | solution 1 for AutobidInapprox.gap_needs_value_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:24:30.381648+00:00
-- url     : https://prove2.me/submissions/de4602d0-8d67-4f09-831c-d95a199f916b

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_a2.hex_c9.Thm_AutobidInapprox_poa_value_ratio

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hgap : (2 - ε) * I.welfare x < I.optAllocWelfare) :
    ∃ i i' j, 0 < I.val i j ∧ I.val i j < ε * I.val i' j := by
  by_contra hcon
  push Not at hcon
  have hρ1 : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε, one_mul]; exact hε1
  have hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ (1 / ε) * I.val i j := by
    intro i i' j hpos
    have h := hcon i i' j hpos
    rw [one_div_mul_eq_div, le_div_iff₀ hε]
    linarith
  have key := poa_value_ratio I hv hNR m x heq (1 / ε) hρ1 hρ
  have := mul_le_mul_of_nonneg_left key hε.le
  have e1 : ε * ((1 / ε) * I.optAllocWelfare) = I.optAllocWelfare := by field_simp
  have e2 : ε * ((2 * (1 / ε) - 1) * I.welfare x) = (2 - ε) * I.welfare x := by field_simp
  rw [e1, e2] at this
  linarith

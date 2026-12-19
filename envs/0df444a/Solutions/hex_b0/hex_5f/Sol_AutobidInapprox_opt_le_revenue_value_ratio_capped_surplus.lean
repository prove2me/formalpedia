-- Prove2me | solution 1 for AutobidInapprox.opt_le_revenue_value_ratio_capped_surplus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:53:04.585175+00:00
-- url     : https://prove2.me/submissions/6e80f53d-92d9-4cd1-84b7-0be207c2d72a

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_0d.hex_5b.Thm_AutobidInapprox_poa_value_ratio_capped_surplus
import Theorems.hex_a3.hex_d3.Thm_AutobidInapprox_poa_capped_surplus

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * I.optAllocWelfare ≤
      (2 * ρ - 1) * I.revenue m x + ρ * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  have h1 := poa_value_ratio_capped_surplus I hv hNR m x heq ρ hρ1 hρ
  have h2 := (poa_capped_surplus I hv hNR m x heq).1
  have hW : I.welfare x = I.revenue m x + ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by linarith
  rw [hW] at h1
  linarith

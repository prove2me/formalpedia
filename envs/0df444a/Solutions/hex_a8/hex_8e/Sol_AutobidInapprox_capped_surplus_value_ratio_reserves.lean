-- Prove2me | solution 1 for AutobidInapprox.capped_surplus_value_ratio_reserves
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:10:11.036748+00:00
-- url     : https://prove2.me/submissions/fda1ae63-c40f-4b70-a6a4-a1b737df21d1

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_df.hex_eb.Thm_AutobidInapprox_capped_surplus_basic
import Theorems.hex_b7.hex_0e.Thm_AutobidInapprox_poa_value_ratio_reserves

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) (hfull : ∀ j, ∑ i, x i j = 1) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * I.optAllocWelfare + (ρ - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      (2 * ρ - 1) * I.welfare x ∧
    ρ * I.optAllocWelfare ≤ (2 * ρ - 1) * I.revenue m x + ρ * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  obtain ⟨hcs, -, -⟩ := capped_surplus_basic I m x heq
  obtain ⟨h1, -⟩ := poa_value_ratio_reserves I hv m x heq hfull ρ hρ1 hρ
  rw [← hcs]
  exact ⟨by linarith, by linarith⟩

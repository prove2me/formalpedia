-- Prove2me | solution 1 for AutobidInapprox.capped_surplus_spread_reserves
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:09:08.420279+00:00
-- url     : https://prove2.me/submissions/3492e172-5acc-4d09-8045-8539f9215f25

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_df.hex_eb.Thm_AutobidInapprox_capped_surplus_basic
import Theorems.hex_9a.hex_2b.Thm_AutobidInapprox_poa_spread_reserves

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) (hfull : ∀ j, ∑ i, x i j = 1) (κ : ℝ) (hκ1 : 1 ≤ κ)
    (hκ : ∀ i i', m i ≤ κ * m i') :
    κ * I.optAllocWelfare + (κ - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      (2 * κ - 1) * I.welfare x ∧
    κ * I.optAllocWelfare ≤ (2 * κ - 1) * I.revenue m x + κ * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  obtain ⟨hcs, -, -⟩ := capped_surplus_basic I m x heq
  obtain ⟨h1, -⟩ := poa_spread_reserves I hv m x heq hfull κ hκ1 hκ
  rw [← hcs]
  exact ⟨by linarith, by linarith⟩

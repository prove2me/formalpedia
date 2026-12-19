-- Prove2me | solution 1 for AutobidInapprox.capped_surplus_bounds_reserves
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:07:02.981243+00:00
-- url     : https://prove2.me/submissions/a63d92ea-93c7-429e-958f-469381831ae2

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_df.hex_eb.Thm_AutobidInapprox_capped_surplus_basic
import Theorems.hex_3e.hex_cc.Thm_AutobidInapprox_poa_cap_reserves
import Theorems.hex_71.hex_d7.Thm_AutobidInapprox_opt_le_welfare_add_revenue_reserves

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) (hfull : ∀ j, ∑ i, x i j = 1) :
    I.optAllocWelfare +
        ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      2 * I.welfare x ∧
    I.M * I.optAllocWelfare +
        (I.M - 1) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤
      (2 * I.M - 1) * I.welfare x ∧
    I.M * I.optAllocWelfare ≤
      (2 * I.M - 1) * I.revenue m x +
        I.M * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) := by
  obtain ⟨hcs, -, -⟩ := capped_surplus_basic I m x heq
  obtain ⟨h1, -⟩ := poa_cap_reserves I hv m x heq hfull
  obtain ⟨h2, -⟩ := opt_le_welfare_add_revenue_reserves I hv m (fun i => (heq.1 i).1) x
    (fun i j => (heq.2.1 i j).1) hfull
  rw [← hcs]
  refine ⟨by linarith, by linarith, by linarith⟩

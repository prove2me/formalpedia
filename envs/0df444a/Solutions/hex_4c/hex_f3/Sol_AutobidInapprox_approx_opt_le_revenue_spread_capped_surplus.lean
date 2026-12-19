-- Prove2me | solution 1 for AutobidInapprox.approx_opt_le_revenue_spread_capped_surplus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:06:02.763906+00:00
-- url     : https://prove2.me/submissions/d8167506-0101-4fee-a2e8-81225a78d193

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_41.hex_4d.Thm_AutobidInapprox_approx_poa_multiplier_spread_capped_surplus
import Theorems.hex_05.hex_87.Thm_AutobidInapprox_approx_welfare_revenue_gap

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (m : N → ℝ) (x y : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y)
    (κ : ℝ) (hκ : ∀ i i', m i ≤ κ * m i') :
    κ * I.welfare y ≤
      (2 * κ - 1 + β) * I.revenue m x +
        κ * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) +
        β * (3 * κ - 2 + 2 * β) * ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) := by
  have h1 := approx_poa_multiplier_spread_capped_surplus I hV hNR β hβ0 hβ1 m x y heq hy κ hκ
  have hg := (approx_welfare_revenue_gap I hNR β m x heq).2
  have hk1 : 1 ≤ κ := by
    have h1 := hκ (Classical.arbitrary N) (Classical.arbitrary N)
    have h2 := (heq.1 (Classical.arbitrary N)).1
    nlinarith
  have hk : 0 ≤ 2 * κ - 1 + β := by linarith
  have := mul_le_mul_of_nonneg_left hg hk
  nlinarith

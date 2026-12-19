-- Prove2me | solution 1 for AutobidInapprox.approx_opt_le_revenue_value_ratio_capped_surplus_strong
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:33:53.113237+00:00
-- url     : https://prove2.me/submissions/8b8403a8-a5e8-4daf-96d8-582c183fd919

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_8d.hex_b4.Thm_AutobidInapprox_approx_welfare_loss_le_revenue_value_ratio_strong
import Theorems.hex_05.hex_87.Thm_AutobidInapprox_approx_welfare_revenue_gap

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (β : ℝ) (hβ1 : β < 1)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x)
    (ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * I.optAllocWelfare ≤
      (2 * ρ - 1) * I.revenue m x +
        ρ * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) +
        ρ * β * ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) := by
  have h1 := approx_welfare_loss_le_revenue_value_ratio_strong I hv hNR β hβ1 m x heq ρ hρ1 hρ
  have h2 := (approx_welfare_revenue_gap I hNR β m x heq).2
  have hρ0 : 0 ≤ ρ := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hρ0
  nlinarith

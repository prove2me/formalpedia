-- Prove2me | solution 1 for SandpileSharpHessianExt.p2_contains_lambda_min_below_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:18:35.365633+00:00
-- url     : https://prove2.me/submissions/34808db9-6a5f-4817-a518-ab202db75908

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution :
    let S : Int := 2
    let α : Int := 0
    let β : Int := -5
    let γ : Int := 8
    (-S < 2 * α) ∧ (-S < 2 * γ) ∧ (-2 * S < α + γ + 2 * β) ∧ (0 < α + γ - 2 * β) ∧
    (α * 2 * 2 + 2 * β * 2 * 1 + γ * 1 * 1 < -S * (2 * 2 + 1 * 1)) := by
  decide

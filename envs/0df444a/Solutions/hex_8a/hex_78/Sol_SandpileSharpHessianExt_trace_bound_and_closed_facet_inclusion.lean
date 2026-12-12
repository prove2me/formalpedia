-- Prove2me | solution 1 for SandpileSharpHessianExt.trace_bound_and_closed_facet_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:19:15.504321+00:00
-- url     : https://prove2.me/submissions/e9d96536-37ed-4e6b-94ef-752ff4282262

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution
    (S α β γ : Int) (hS : 1 ≤ S)
    (h_diag_plus : -2 * S < α + γ + 2 * β)
    (h_diag_minus : 0 < α + γ - 2 * β) :
    (-S < α + γ) ∧
    (2 * α = -S → (-S < α) ∧ (-S < 3 * α + γ - 2 * β) ∧ (-3 * S ≤ 3 * α + γ + 2 * β)) := by
  refine ⟨by omega, ?_⟩
  intro hfac
  exact ⟨by omega, by omega, by omega⟩

-- Prove2me | solution 1 for SandpileSharpHessianExt.pext_active_facets_on_nonpos_trace
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:19:32.105575+00:00
-- url     : https://prove2.me/submissions/1813f53b-1389-48df-9fe4-824940b3e6d0

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution
    (S α β γ : Int)
    (h_tr : α + γ ≤ 0)
    (h_ext_minus : -S < 3 * α + γ - 2 * β)
    (h_ext_plus : -3 * S ≤ 3 * α + γ + 2 * β) :
    (-S < α) ∧ (2 * α ≤ -S → -S < 2 * γ) := by
  refine ⟨by omega, ?_⟩
  intro ha
  omega

-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.cauchyCoeffVanishesV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:37:03.171521+00:00
-- url     : https://prove2.me/submissions/9b94382d-4b85-432f-ba9a-e85c91acb877

import Mathlib
open Filter Topology
open scoped Topology
set_option autoImplicit false
theorem solution
    (c : Nat → Real) (hc0 : ∀ n, 0 ≤ c n)
    (hlim : Tendsto c atTop (nhds 0)) :
    Tendsto (fun n => 2 * c n) atTop (nhds 0) := by
  have h2 : Tendsto (fun _ : Nat => (2 : Real)) atTop (nhds 2) :=
    tendsto_const_nhds
  have h := h2.mul hlim
  simpa using h

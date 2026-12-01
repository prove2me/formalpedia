-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.discountProdNonneg
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:28:25.138022+00:00
-- url     : https://prove2.me/submissions/b0670a4e-2894-434c-b8b0-835889589ff4

import Mathlib
set_option autoImplicit false
theorem solution (f : Nat → Real) (n : Nat)
    (hf : ∀ i ∈ Finset.range n, 0 ≤ f i) :
    0 ≤ ∏ i ∈ Finset.range n, f i :=
  Finset.prod_nonneg hf

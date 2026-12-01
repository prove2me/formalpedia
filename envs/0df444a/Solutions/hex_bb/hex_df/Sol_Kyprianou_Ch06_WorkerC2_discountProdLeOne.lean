-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC2.discountProdLeOne
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:30:15.97692+00:00
-- url     : https://prove2.me/submissions/7ff27216-6efb-4ce5-ad04-9f66e3905e4b

import Mathlib
set_option autoImplicit false
theorem solution (f : Nat → Real) (n : Nat)
    (h0 : ∀ i ∈ Finset.range n, 0 ≤ f i)
    (h1 : ∀ i ∈ Finset.range n, f i ≤ 1) :
    ∏ i ∈ Finset.range n, f i ≤ 1 :=
  Finset.prod_le_one h0 h1

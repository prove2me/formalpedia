-- Prove2me | solution 1 for GlobalTheory.TorRef.BalancedTrait.two_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T21:46:22.850231+00:00
-- url     : https://prove2.me/submissions/1bde109f-e0fb-474c-9dca-712dcc0b4ca2

import Mathlib
set_option autoImplicit false
noncomputable section
theorem solution {X : Type} [AddCommGroup X] (be : LinearMap.BilinForm ℤ X) (hs : ∀ y z, be y z = be z y)
    (y z : X) : 2 * be y z = be (y + z) (y + z) - be y y - be z z := by
  simp only [map_add, LinearMap.add_apply]
  rw [hs z y]; ring

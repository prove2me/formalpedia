-- Prove2me | solution 1 for Sublemma.MO.mo_158836
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:59:27.973806+00:00
-- url     : https://prove2.me/submissions/ae3fd06d-4d72-45c3-ace6-ea50b63facd1

import Mathlib

set_option autoImplicit false

theorem solution : ∀ p k : ℕ, p.Prime → 0 < k → ∀ x : ZMod p,
    (Algebra.trace (ZMod p) (ZMod p) x = 0 ∧
      Algebra.trace (ZMod p) (ZMod p) (x ^ k) = 0) ↔ x = 0 := by
  intro p k hp hk x
  simp only [Algebra.trace_self_apply]
  constructor
  · exact And.left
  · intro hx
    subst x
    exact ⟨rfl, zero_pow (by omega)⟩

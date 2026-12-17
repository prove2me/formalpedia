-- Prove2me | solution 1 for Sublemma.MO.mo_44918
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:57:19.647389+00:00
-- url     : https://prove2.me/submissions/99b0f74b-5264-45be-aeea-d93ceeedb4ef

import Mathlib

set_option autoImplicit false

theorem solution : ∀ (C B A : Type) [CommRing C] [CommRing B] [CommRing A]
    [Algebra C B] [Algebra B A] [Algebra C A] [IsScalarTower C B A]
    [Module.Free C B] [Module.Finite C B] [Module.Free B A] [Module.Finite B A] (a : A),
    Algebra.norm C a = Algebra.norm C (Algebra.norm B a) := by
  intro C B A _ _ _ _ _ _ _ _ _ _ _ a
  exact (Algebra.norm_norm (R := C) (S := B)).symm

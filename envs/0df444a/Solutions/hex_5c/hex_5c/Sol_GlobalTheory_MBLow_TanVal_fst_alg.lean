-- Prove2me | solution 1 for GlobalTheory.MBLow.TanVal.fst_alg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:20:15.404991+00:00
-- url     : https://prove2.me/submissions/0cb4246d-6163-42be-9d9f-e9358baaf19b

import Mathlib
set_option autoImplicit false

theorem solution (C : Type) [Field C] :
    (TrivSqZeroExt.fstHom C C C).toRingHom.comp (algebraMap C (DualNumber C)) = RingHom.id C := by
  ext x
  simp

-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.natCast_sub_injective
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:12:16.757893+00:00
-- url     : https://prove2.me/submissions/a10332c1-30d9-4fa6-8880-4752c6b11ad9

import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Basic

set_option autoImplicit false

theorem solution {k : Type*} [Field k] [CharZero k] (c : k) :
    Function.Injective (fun n : ℕ => c - (n : k)) := by
  intro n m h
  exact Nat.cast_injective ((sub_right_inj.mp h))

#print axioms solution

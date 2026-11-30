-- Prove2me | solution 1 for ascPochhammer_eval_shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:28.118055+00:00
-- url     : https://prove2.me/submissions/84177f8f-be82-4af3-98f0-3868ace0dd4f

module
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities

set_option autoImplicit true
@[expose] public section
open Polynomial
public section
noncomputable section
theorem _root_.solution {R : Type*} [CommSemiring R] (p : R) (n : ℕ) :
    p * (ascPochhammer R n).eval (p + 1) =
      (p + n) * (ascPochhammer R n).eval p := by
  have h := congrArg (Polynomial.eval p) (ascPochhammer_succ_left R n)
  simpa [ascPochhammer_succ_eval, mul_comm] using h.symm

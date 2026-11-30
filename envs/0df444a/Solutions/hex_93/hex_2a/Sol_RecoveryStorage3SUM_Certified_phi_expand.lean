-- Prove2me | solution 1 for RecoveryStorage3SUM.Certified.phi_expand
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:19:23.489244+00:00
-- url     : https://prove2.me/submissions/8aff1a7f-d2b4-4c03-b5cd-917896c01a12

import Mathlib
import Definitions.hex_ab.hex_3c.Def_RecoveryStorage3SUM_Certified

set_option autoImplicit false

open RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Certified in
theorem solution (A B : Finset ℤ) (p : ℕ) (c : ℤ) :
    phi A B p c = U A B p 2 (residue p c) - 2 * c * U A B p 1 (residue p c) +
      c ^ 2 * U A B p 0 (residue p c) := by
  unfold phi U
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

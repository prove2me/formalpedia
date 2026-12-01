-- Prove2me | solution 1 for BSDDeuring.sum_quadraticChar_comp_eq_mul_of_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:04:22.530736+00:00
-- url     : https://prove2.me/submissions/f185f0d9-791a-4fb8-b3bf-c20eb28a21f6

import Mathlib.Tactic
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Definitions.hex_86.hex_24.Def_BSDTwist
import Definitions.hex_d9.hex_e0.Def_BSDDeuring

set_option autoImplicit true
open BSDDeuring
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
namespace BSDDeuring
theorem _root_.solution {f : F → F} (hf : Function.Odd f) :
    ∑ x : F, quadraticChar F (f x) = quadraticChar F (-1) * ∑ x : F, quadraticChar F (f x) :=
  calc ∑ x : F, quadraticChar F (f x)
    _ = ∑ x : F, quadraticChar F (f (-x)) :=
        (Fintype.sum_equiv (Equiv.neg F) _ _ fun _ => rfl).symm
    _ = ∑ x : F, quadraticChar F (-1) * quadraticChar F (f x) :=
        Finset.sum_congr rfl fun x _ => by
          rw [hf x, show -f x = (-1) * f x by ring, map_mul]
    _ = quadraticChar F (-1) * ∑ x : F, quadraticChar F (f x) := (Finset.mul_sum ..).symm
end BSDDeuring

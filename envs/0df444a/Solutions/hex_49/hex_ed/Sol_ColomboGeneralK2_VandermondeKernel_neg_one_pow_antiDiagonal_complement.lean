-- Prove2me | solution 1 for ColomboGeneralK2.VandermondeKernel.neg_one_pow_antiDiagonal_complement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:18:59.641193+00:00
-- url     : https://prove2.me/submissions/8337ce25-80f9-4ba4-b6f0-d308559beb48

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section
namespace ColomboGeneralK2.VandermondeKernel
theorem _root_.solution (m : Nat) (t : Fin (m + 2)) :
    (-1 : K) ^ (2 * m + 3 - (t : Nat)) = -((-1 : K) ^ (t : Nat)) := by
  have ht : (t : Nat) ≤ 2 * m + 3 := by omega
  have hsq :
      (-1 : K) ^ (t : Nat) * (-1 : K) ^ (t : Nat) = 1 := by
    rw [← pow_add, (Even.add_self (t : Nat)).neg_one_pow]
  have hodd : Odd (2 * m + 3) := ⟨m + 1, by omega⟩
  calc
    (-1 : K) ^ (2 * m + 3 - (t : Nat)) =
        (-1 : K) ^ (2 * m + 3 - (t : Nat)) * 1 := by rw [mul_one]
    _ = (-1 : K) ^ (2 * m + 3 - (t : Nat)) *
          (((-1 : K) ^ (t : Nat)) * ((-1 : K) ^ (t : Nat))) := by rw [hsq]
    _ = (((-1 : K) ^ (2 * m + 3 - (t : Nat))) *
          ((-1 : K) ^ (t : Nat))) * ((-1 : K) ^ (t : Nat)) := by ring
    _ = (-1 : K) ^ (2 * m + 3) * ((-1 : K) ^ (t : Nat)) := by
      rw [← pow_add, Nat.sub_add_cancel ht]
    _ = -((-1 : K) ^ (t : Nat)) := by rw [hodd.neg_one_pow]; ring
end ColomboGeneralK2.VandermondeKernel

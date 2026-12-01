-- Prove2me | solution 1 for Smith.smith_clasico_de_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:12:41.300738+00:00
-- url     : https://prove2.me/submissions/6a3c8185-6052-4202-8f53-88922ee859a5

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant
import Theorems.hex_4a.hex_2d.Thm_Smith_smithF_determinant

set_option autoImplicit true
open Matrix Redheffer
open Smith
namespace Smith
theorem _root_.solution (N : ℕ) :
    (smithF N (fun n => (n : ℤ))).det = ∏ i : Fin N, (Nat.totient ((i : ℕ) + 1) : ℤ) := by
  apply smithF_determinant N (fun n => (n : ℤ)) (fun n => (Nat.totient n : ℤ))
  intro m hm
  rw [← Nat.cast_sum, Nat.sum_totient]
end Smith

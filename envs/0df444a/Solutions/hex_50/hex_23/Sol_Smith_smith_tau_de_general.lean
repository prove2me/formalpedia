-- Prove2me | solution 1 for Smith.smith_tau_de_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:12:45.739262+00:00
-- url     : https://prove2.me/submissions/f347bfdf-f3e4-4008-ba91-af129b2027c4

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
    (smithF N (fun n => (n.divisors.card : ℤ))).det = 1 := by
  have h := smithF_determinant N (fun n => (n.divisors.card : ℤ)) (fun _ => (1 : ℤ))
    (by intro m hm; rw [Finset.card_eq_sum_ones]; push_cast; rfl)
  simpa using h
end Smith

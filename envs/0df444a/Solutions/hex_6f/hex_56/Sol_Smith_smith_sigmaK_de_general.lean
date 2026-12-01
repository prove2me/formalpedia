-- Prove2me | solution 1 for Smith.smith_sigmaK_de_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:12:50.562692+00:00
-- url     : https://prove2.me/submissions/c6e3332e-918c-4ec3-bf93-390f77b90ac9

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
theorem _root_.solution (N k : ℕ) :
    (smithF N (fun n => (ArithmeticFunction.sigma k n : ℤ))).det
      = (∏ i : Fin N, ((i : ℕ) + 1 : ℤ)) ^ k := by
  have h := smithF_determinant N (fun n => (ArithmeticFunction.sigma k n : ℤ))
    (fun d => (d : ℤ) ^ k) (by
      intro m hm
      rw [ArithmeticFunction.sigma_apply]
      push_cast
      rfl)
  rw [h, ← Finset.prod_pow]
  push_cast
  ring
end Smith

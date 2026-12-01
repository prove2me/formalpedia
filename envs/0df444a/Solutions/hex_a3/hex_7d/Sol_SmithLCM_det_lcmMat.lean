-- Prove2me | solution 1 for SmithLCM.det_lcmMat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:10:57.449792+00:00
-- url     : https://prove2.me/submissions/33881a98-7b07-4c5b-b50a-6dff8b72bd49

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
import Definitions.hex_a5.hex_f7.Def_SmithLCM
import Theorems.hex_c3.hex_c0.Thm_SmithLCM_smithR_determinant
import Theorems.hex_69.hex_89.Thm_SmithLCM_lcmMat_eq
import Theorems.hex_f7.hex_eb.Thm_SmithLCM_det_diagId

set_option autoImplicit true
open Matrix
open SmithLCM
variable {R : Type*} [CommRing R]
namespace SmithLCM
theorem _root_.solution (N : ℕ) (g : ℕ → ℚ)
    (hyp : ∀ m, 1 ≤ m → (1 : ℚ) / m = ∑ d ∈ Nat.divisors m, g d) :
    (lcmMat N).det
      = (∏ i : Fin N, (((i : ℕ) + 1 : ℕ) : ℚ))
        * (∏ i : Fin N, (((i : ℕ) + 1 : ℕ) : ℚ))
        * ∏ i : Fin N, g ((i : ℕ) + 1) := by
  rw [lcmMat_eq N, Matrix.det_mul, Matrix.det_mul, det_diagId,
      smithR_determinant N (fun m => (1 : ℚ) / m) g hyp]
  ring
end SmithLCM

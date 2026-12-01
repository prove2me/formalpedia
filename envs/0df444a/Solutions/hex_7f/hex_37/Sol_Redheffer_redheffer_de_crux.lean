-- Prove2me | solution 1 for Redheffer.redheffer_de_crux
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:08:35.457155+00:00
-- url     : https://prove2.me/submissions/54830ce9-0987-4fd9-b81e-347675d0cd08

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Theorems.hex_7e.hex_76.Thm_Redheffer_redheffer_reduccion

set_option autoImplicit true
open Matrix
open scoped ArithmeticFunction.Moebius
open Redheffer
namespace Redheffer
theorem _root_.solution (N : ℕ)
    (crux : ((zeta (N + 1)).updateCol 0 (fun i => if i = 0 then 0 else 1)).det
              = mertens (N + 1) - 1) :
    (redheffer (N + 1)).det = mertens (N + 1) := by
  rw [redheffer_reduccion, crux]; ring
end Redheffer

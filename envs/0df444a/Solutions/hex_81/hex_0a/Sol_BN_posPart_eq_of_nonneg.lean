-- Prove2me | solution 1 for BN.posPart_eq_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:38:40.161377+00:00
-- url     : https://prove2.me/submissions/bdcc844a-1108-458b-a923-eefadaff0fcd

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}
namespace BN
theorem _root_.solution (X : Matrix m n ℝ) {i : m} {j : n}
    (h : 0 ≤ X i j) : posPart X i j = X i j :=
  max_eq_left h
end BN

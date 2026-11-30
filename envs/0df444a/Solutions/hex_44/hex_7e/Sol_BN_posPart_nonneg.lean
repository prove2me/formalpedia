-- Prove2me | solution 1 for BN.posPart_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:41:07.07907+00:00
-- url     : https://prove2.me/submissions/dd7d7751-2afc-464f-bb23-04434d02dd53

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
theorem _root_.solution (X : Matrix m n ℝ) (i : m) (j : n) :
    0 ≤ posPart X i j :=
  le_max_right _ _
end BN

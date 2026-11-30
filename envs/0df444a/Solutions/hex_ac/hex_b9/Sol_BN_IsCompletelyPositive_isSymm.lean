-- Prove2me | solution 1 for BN.IsCompletelyPositive.isSymm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:44:49.860008+00:00
-- url     : https://prove2.me/submissions/732719c4-0d52-49c1-bd3a-bfc2052f67a2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Theorems.hex_91.hex_fa.Thm_BN_IsCompletelyPositive_isHermitian

set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [DecidableEq n]
namespace BN
namespace IsCompletelyPositive
theorem _root_.solution {C : Matrix n n ℝ} (hC : IsCompletelyPositive C) :
    C.IsSymm :=
  isHermitian_iff_isSymm.mp hC.isHermitian
end IsCompletelyPositive
end BN

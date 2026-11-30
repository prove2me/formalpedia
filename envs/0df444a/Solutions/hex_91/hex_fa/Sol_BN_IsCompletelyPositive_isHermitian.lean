-- Prove2me | solution 1 for BN.IsCompletelyPositive.isHermitian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:24:28.118703+00:00
-- url     : https://prove2.me/submissions/2cad6376-2b07-456e-b736-b5cbce435835

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Theorems.hex_d8.hex_bd.Thm_BN_IsCompletelyPositive_posSemidef

set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [DecidableEq n]
namespace BN
namespace IsCompletelyPositive
theorem _root_.solution {C : Matrix n n ℝ} (hC : IsCompletelyPositive C) :
    C.IsHermitian :=
  hC.posSemidef.isHermitian
end IsCompletelyPositive
end BN

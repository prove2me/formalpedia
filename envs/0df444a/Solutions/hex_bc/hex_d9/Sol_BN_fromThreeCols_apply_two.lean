-- Prove2me | solution 1 for BN.fromThreeCols_apply_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:41:41.15277+00:00
-- url     : https://prove2.me/submissions/a45a9b9b-0a1b-4174-bcc2-a53dd8aeca32

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N

set_option autoImplicit true
open BN
open Function Matrix Set
open scoped Matrix
noncomputable section
namespace BN
theorem _root_.solution (c0 c1 c2 : Fin 3 → ℝ) (i : Fin 3) :
    fromThreeCols c0 c1 c2 i 2 = c2 i := rfl
end BN

-- Prove2me | solution 1 for BN.continuous_vecMulVec_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:46:23.863858+00:00
-- url     : https://prove2.me/submissions/150c22de-7e63-4c56-993e-317f0bff6f65

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Sequences
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed

set_option autoImplicit true
open Matrix Set Filter
open scoped Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution :
    Continuous fun p : n → ℝ ↦ vecMulVec p p :=
  continuous_id.matrix_vecMulVec continuous_id
end BN

-- Prove2me | solution 2 for BN.continuous_vecMulVec_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:39:59.251427+00:00
-- url     : https://prove2.me/submissions/1ee3792e-d18f-442e-b7cc-c0d220a0967b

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
theorem solution :
    Continuous fun p : n → ℝ ↦ vecMulVec p p := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)

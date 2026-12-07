-- Prove2me | solution 2 for BN.continuous_sum_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:51:12.942799+00:00
-- url     : https://prove2.me/submissions/6445e9f4-542e-4e29-8d05-c9b65a6de65a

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
theorem solution {q : ℕ} :
    Continuous fun p : Fin q → n → ℝ ↦ ∑ a, vecMulVec (p a) (p a) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)

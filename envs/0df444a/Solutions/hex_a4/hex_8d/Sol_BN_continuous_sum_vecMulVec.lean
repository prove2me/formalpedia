-- Prove2me | solution 1 for BN.continuous_sum_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:50:15.527176+00:00
-- url     : https://prove2.me/submissions/dcfc1ddb-275f-4827-9a71-c4345181c8ad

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
theorem _root_.solution {q : ℕ} :
    Continuous fun p : Fin q → n → ℝ ↦ ∑ a, vecMulVec (p a) (p a) :=
  continuous_finsetSum _ fun a _ ↦ (continuous_apply a).matrix_vecMulVec (continuous_apply a)
end BN

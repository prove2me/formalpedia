-- Prove2me | solution 1 for BN.trace_sum_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:53:40.210439+00:00
-- url     : https://prove2.me/submissions/4393f549-0972-4735-8f33-9cfad62b4bc0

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
theorem _root_.solution {q : ℕ} (p : Fin q → n → ℝ) :
    (∑ a, vecMulVec (p a) (p a)).trace = ∑ a, ∑ i, p a i ^ 2 := by
  simp [trace_sum, trace_vecMulVec, dotProduct, sq]
end BN

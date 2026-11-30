-- Prove2me | solution 1 for BN.isCompletelyPositive_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:13:29.914478+00:00
-- url     : https://prove2.me/submissions/cf96b44c-c6c5-4160-8568-48a4b4214043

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
theorem _root_.solution : IsCompletelyPositive (0 : Matrix n n ℝ) :=
  ⟨0, fun a ↦ isEmptyElim a, fun a ↦ isEmptyElim a, by simp⟩
end BN

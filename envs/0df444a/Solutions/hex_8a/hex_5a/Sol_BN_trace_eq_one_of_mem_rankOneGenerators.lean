-- Prove2me | solution 1 for BN.trace_eq_one_of_mem_rankOneGenerators
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:49:52.603022+00:00
-- url     : https://prove2.me/submissions/1c3244a2-7800-4e0f-92ee-7db47cc250c6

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
theorem _root_.solution {C : Matrix n n ℝ}
    (hC : C ∈ rankOneGenerators) : C.trace = 1 := by
  obtain ⟨p, ⟨_, hsq⟩, rfl⟩ := hC
  simpa [trace_vecMulVec, dotProduct, sq] using hsq
end BN

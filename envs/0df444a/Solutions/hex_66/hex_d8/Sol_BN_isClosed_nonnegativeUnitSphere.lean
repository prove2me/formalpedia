-- Prove2me | solution 1 for BN.isClosed_nonnegativeUnitSphere
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:47:19.185022+00:00
-- url     : https://prove2.me/submissions/0c201333-bb91-46b8-b07c-8cf7635aa525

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
theorem _root_.solution : IsClosed (nonnegativeUnitSphere (n := n)) := by
  have hnn : IsClosed {p : n → ℝ | 0 ≤ p} := by
    have : {p : n → ℝ | 0 ≤ p} = univ.pi fun _ ↦ Ici (0 : ℝ) := by
      ext p
      simp [Pi.le_def]
    rw [this]
    exact isClosed_set_pi fun _ _ ↦ isClosed_Ici
  have hsph : IsClosed {p : n → ℝ | ∑ i, p i ^ 2 = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2) continuous_const
  exact hnn.inter hsph
end BN

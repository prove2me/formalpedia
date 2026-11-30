-- Prove2me | solution 1 for BN.isCompact_chiVec3Param
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:07:32.300243+00:00
-- url     : https://prove2.me/submissions/de7aacbc-d9c3-4248-87da-ac51eb9a2696

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_fa.hex_28.Def_BN_Spectral_Conic
import Theorems.hex_28.hex_c1.Thm_BN_mem_pi_Icc_iff
import Theorems.hex_00.hex_2d.Thm_BN_isClosed_chiVec3Param

set_option autoImplicit true
open BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution : IsCompact (chiVec3Param G) := by
  have hbox : IsCompact
      {p : (V → ℝ) × (V → ℝ) |
        (∀ i, p.1 i ∈ Icc (-1 : ℝ) 1) ∧ ∀ i, p.2 i ∈ Icc (-1 : ℝ) 1} := by
    have hi : IsCompact (univ.pi fun _ : V => Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have : {p : (V → ℝ) × (V → ℝ) |
        (∀ i, p.1 i ∈ Icc (-1 : ℝ) 1) ∧ ∀ i, p.2 i ∈ Icc (-1 : ℝ) 1} =
        (univ.pi fun _ : V => Icc (-1 : ℝ) 1) ×ˢ
          (univ.pi fun _ : V => Icc (-1 : ℝ) 1) := by
      ext p
      exact ⟨fun h => ⟨mem_pi_Icc_iff.2 h.1, mem_pi_Icc_iff.2 h.2⟩,
        fun h => ⟨mem_pi_Icc_iff.1 h.1, mem_pi_Icc_iff.1 h.2⟩⟩
    rw [this]
    exact hi.prod hi
  refine hbox.of_isClosed_subset isClosed_chiVec3Param ?_
  intro p hp
  exact ⟨hp.1, hp.2.1⟩
end BN

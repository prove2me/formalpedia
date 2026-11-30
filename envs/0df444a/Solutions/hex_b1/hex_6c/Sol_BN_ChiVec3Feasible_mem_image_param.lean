-- Prove2me | solution 1 for BN.ChiVec3Feasible.mem_image_param
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:07:45.535554+00:00
-- url     : https://prove2.me/submissions/3ea7b640-1ab4-4bdf-a1c5-db931e30467d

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
import Theorems.hex_e7.hex_22.Thm_BN_exists_add_vecMulVec_of_posSemidef_rank_le_two
import Theorems.hex_e6.hex_f7.Thm_BN_mem_chiVec3Param_of_add_vecMulVec

set_option autoImplicit true
open BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
namespace BN
namespace ChiVec3Feasible
theorem _root_.solution {X : Matrix V V ℝ}
    (hX : ChiVec3Feasible G X) :
    X ∈ (fun p : (V → ℝ) × (V → ℝ) => vecMulVec p.1 p.1 + vecMulVec p.2 p.2) ''
      chiVec3Param G := by
  obtain ⟨u, v, rfl⟩ :=
    exists_add_vecMulVec_of_posSemidef_rank_le_two hX.1 hX.2.1
  exact ⟨(u, v), mem_chiVec3Param_of_add_vecMulVec rfl hX.2.2.1 hX.2.2.2, rfl⟩
end ChiVec3Feasible
end BN

-- Prove2me | solution 1 for BN.chiVec3_le_cliqueNum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:42:40.773722+00:00
-- url     : https://prove2.me/submissions/5e433b40-55ae-41a1-9808-7179cfde1ea0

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
import Theorems.hex_0e.hex_61.Thm_BN_chiVec3FeasibleSet_nonempty
import Theorems.hex_d8.hex_4e.Thm_BN_inner_le_cliqueNum_of_chiVec3Feasible

set_option autoImplicit true
open BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution [Nonempty V] :
    chiVec3 G ≤ G.cliqueNum := by
  refine csSup_le ?_ ?_
  · exact (chiVec3FeasibleSet_nonempty (G := G)).image _
  · rintro _ ⟨X, hX, rfl⟩
    exact inner_le_cliqueNum_of_chiVec3Feasible hX
end BN

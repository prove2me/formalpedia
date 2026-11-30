-- Prove2me | solution 1 for BN.isCompact_chiVec3FeasibleSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:26:24.075163+00:00
-- url     : https://prove2.me/submissions/b9d6a752-fbac-48e6-bc11-4757cf46f230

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
import Theorems.hex_df.hex_05.Thm_BN_continuous_add_vecMulVec
import Theorems.hex_ac.hex_ef.Thm_BN_isCompact_chiVec3Param
import Theorems.hex_12.hex_15.Thm_BN_chiVec3FeasibleSet_eq_image

set_option autoImplicit true
open BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution : IsCompact {X : Matrix V V ℝ | ChiVec3Feasible G X} := by
  rw [chiVec3FeasibleSet_eq_image]
  exact isCompact_chiVec3Param.image continuous_add_vecMulVec
end BN

-- Prove2me | solution 1 for BN.bddAbove_image_inner_chiVec3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:35:15.230174+00:00
-- url     : https://prove2.me/submissions/e5e62d26-ccff-472f-9092-f47d94805f7f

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
import Theorems.hex_cd.hex_27.Thm_BN_continuous_inner_self
import Theorems.hex_83.hex_53.Thm_BN_isCompact_chiVec3FeasibleSet

set_option autoImplicit true
open BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution :
    BddAbove ((fun X : Matrix V V ℝ => inner X X) '' {X | ChiVec3Feasible G X}) :=
  isCompact_chiVec3FeasibleSet.image continuous_inner_self |>.bddAbove
end BN

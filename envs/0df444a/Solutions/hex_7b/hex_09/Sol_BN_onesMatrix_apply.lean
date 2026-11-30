-- Prove2me | solution 1 for BN.onesMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:01:38.051468+00:00
-- url     : https://prove2.me/submissions/54df795e-03c4-490f-8d4a-201b85ee5c8b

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

set_option autoImplicit true
open BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution (i j : V) : onesMatrix i j = 1 :=
  rfl
end BN

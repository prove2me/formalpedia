-- Prove2me | solution 1 for BN.ChiVec3Feasible.of_mem_image_param
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:59:21.50153+00:00
-- url     : https://prove2.me/submissions/2fd85a6b-846c-40a3-a2fa-24cc23141c9f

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
import Theorems.hex_43.hex_24.Thm_BN_posSemidef_add_vecMulVec
import Theorems.hex_4f.hex_a6.Thm_BN_rank_add_vecMulVec_le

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
    (hX : X ∈ (fun p : (V → ℝ) × (V → ℝ) => vecMulVec p.1 p.1 + vecMulVec p.2 p.2) ''
      chiVec3Param G) :
    ChiVec3Feasible G X := by
  obtain ⟨⟨u, v⟩, hp, rfl⟩ := hX
  refine ⟨posSemidef_add_vecMulVec u v, rank_add_vecMulVec_le u v, hp.2.2.1, hp.2.2.2⟩
end ChiVec3Feasible
end BN

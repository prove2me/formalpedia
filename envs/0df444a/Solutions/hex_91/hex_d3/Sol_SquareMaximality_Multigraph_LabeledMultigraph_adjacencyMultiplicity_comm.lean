-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMultiplicity_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:03:07.239668+00:00
-- url     : https://prove2.me/submissions/59cc64d2-961f-43c2-a74d-13d3cd0819b0

import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_40.hex_6c.Def_SquareMaximality_Multigraph_Laplacian
import Theorems.hex_23.hex_d7.Thm_SquareMaximality_Multigraph_LabeledMultigraph_edgeMultiplicity_comm
import Theorems.hex_7e.hex_1d.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMultiplicity_of_ne

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
open scoped Matrix
variable {V E : Type*} (G : LabeledMultigraph V E)
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.laplacianDecidableEqVertex
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution [Finite E] (u v : V) :
    G.adjacencyMultiplicity u v = G.adjacencyMultiplicity v u := by
  by_cases h : u = v
  · subst v
    rfl
  · rw [G.adjacencyMultiplicity_of_ne h,
      G.adjacencyMultiplicity_of_ne (Ne.symm h), G.edgeMultiplicity_comm]
end SquareMaximality.Multigraph.LabeledMultigraph

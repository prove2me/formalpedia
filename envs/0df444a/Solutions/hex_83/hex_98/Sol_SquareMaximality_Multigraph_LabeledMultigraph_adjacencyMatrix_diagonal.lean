-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:01:01.951503+00:00
-- url     : https://prove2.me/submissions/2be649d2-82bc-4328-bf48-ffa96375fe74

import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_40.hex_6c.Def_SquareMaximality_Multigraph_Laplacian

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
open scoped Matrix
variable {V E : Type*} (G : LabeledMultigraph V E)
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.laplacianDecidableEqVertex
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution [Finite E] (u : V) : G.adjacencyMatrix u u = 0 :=
  G.adjacencyMultiplicity_self u
end SquareMaximality.Multigraph.LabeledMultigraph

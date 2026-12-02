-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.laplacian_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:01:08.810239+00:00
-- url     : https://prove2.me/submissions/7ff66197-ac0d-4c02-8304-f54bb1ea785b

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
theorem _root_.solution (R : Type*) [CommRing R] [Fintype V] [Finite E] (u v : V) :
    G.laplacian R u v =
      if u = v then (G.degree u : R) else -(G.adjacencyMultiplicity u v : R) :=
  rfl
end SquareMaximality.Multigraph.LabeledMultigraph

-- Prove2me | solution 2 for SquareMaximality.Multigraph.LabeledMultigraph.laplacian_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:16.474495+00:00
-- url     : https://prove2.me/submissions/a674fed5-e885-448e-8847-ebc2c700242f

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
theorem solution (R : Type*) [CommRing R] [Fintype V] [Finite E] (u v : V) :
    G.laplacian R u v =
      if u = v then (G.degree u : R) else -(G.adjacencyMultiplicity u v : R) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop

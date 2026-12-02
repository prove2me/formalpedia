-- Prove2me | solution 1 for SquareMaximality.Dual.dirichletEnergy_eq_pairSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:22:57.854928+00:00
-- url     : https://prove2.me/submissions/0574e922-97e3-4c38-9974-dafee8395670

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u
namespace SquareMaximality.Dual
theorem _root_.solution
    {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℝ) :
    dirichletEnergy G f =
      (∑ p ∈ adjacencyPairFinset G, (f p.1 - f p.2) ^ 2) / 2 := by
  rfl
end SquareMaximality.Dual

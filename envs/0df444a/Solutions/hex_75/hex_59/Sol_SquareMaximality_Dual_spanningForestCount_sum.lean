-- Prove2me | solution 1 for SquareMaximality.Dual.spanningForestCount_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:25:58.69248+00:00
-- url     : https://prove2.me/submissions/3f1f2c17-43dd-44e4-9810-3958204fea7e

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
    {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    spanningForestCount (G ⊕g H) =
      spanningForestCount G * spanningForestCount H := by
  rw [spanningForestCount, spanningForestCount, spanningForestCount,
    Nat.card_congr (spanningForestSumEquiv G H), Nat.card_prod]
end SquareMaximality.Dual

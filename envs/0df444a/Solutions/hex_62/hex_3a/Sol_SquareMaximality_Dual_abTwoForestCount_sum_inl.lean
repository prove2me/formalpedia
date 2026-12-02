-- Prove2me | solution 1 for SquareMaximality.Dual.abTwoForestCount_sum_inl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:26:03.60038+00:00
-- url     : https://prove2.me/submissions/72473785-817a-4f3a-aa42-e0ba2043dc75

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
    (G : SimpleGraph V) (H : SimpleGraph W) (a b : V) :
    abTwoForestCount (G ⊕g H) (Sum.inl a) (Sum.inl b) =
      abTwoForestCount G a b * spanningForestCount H := by
  rw [abTwoForestCount, abTwoForestCount, spanningForestCount,
    Nat.card_congr (abTwoForestSumEquiv G H a b), Nat.card_prod]
end SquareMaximality.Dual

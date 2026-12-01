-- Prove2me | solution 1 for GreedyUniformity.precedes_reverse_iff_not
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:10:30.392862+00:00
-- url     : https://prove2.me/submissions/04b8d8b5-39b5-4d0b-bd81-0c231093f182

module
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_10.hex_e2.Def_GreedyUniformity_MixedSpiderOrderCount
public import Theorems.hex_8f.hex_5c.Thm_GreedyUniformity_precedes_or_precedes_of_isVertexOrder
public import Theorems.hex_28.hex_ba.Thm_GreedyUniformity_not_precedes_reverse_of_isVertexOrder

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    {order : List V} (horder : IsVertexOrder order)
    {x y : V} (hxy : x ≠ y) :
    Precedes order y x ↔ ¬ Precedes order x y := by
  constructor
  · intro hyx hxyPrec
    exact (not_precedes_reverse_of_isVertexOrder horder hxy hxyPrec) hyx
  · intro hnot
    rcases precedes_or_precedes_of_isVertexOrder horder hxy with hxyPrec | hyxPrec
    · exact (hnot hxyPrec).elim
    · exact hyxPrec
end GreedyUniformity

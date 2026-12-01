-- Prove2me | solution 1 for GreedyUniformity.precedes_trans_of_isVertexOrder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:13:17.046737+00:00
-- url     : https://prove2.me/submissions/31246ac8-a633-4ff8-a749-bfb542bfe943

module
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
public import Definitions.hex_80.hex_2e.Def_GreedyUniformity_MixedSpiderFibreCount
public import Theorems.hex_93.hex_d1.Thm_GreedyUniformity_isVertexOrder_nodup
public import Theorems.hex_3d.hex_3c.Thm_GreedyUniformity_precedes_idxOf_lt
public import Theorems.hex_8f.hex_5c.Thm_GreedyUniformity_precedes_or_precedes_of_isVertexOrder


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    {V : Type*} [Fintype V] [DecidableEq V]
    {order : List V} (horder : IsVertexOrder order)
    {x y z : V} (hxy : Precedes order x y)
    (hyz : Precedes order y z) :
    Precedes order x z := by
  have hnodup := isVertexOrder_nodup horder
  have hxylt := precedes_idxOf_lt hnodup hxy
  have hyzlt := precedes_idxOf_lt hnodup hyz
  have hxz : x ≠ z := by
    intro hxz
    subst z
    omega
  rcases precedes_or_precedes_of_isVertexOrder horder hxz with hxzPrec | hzxPrec
  · exact hxzPrec
  · have hzxlt := precedes_idxOf_lt hnodup hzxPrec
    omega
end GreedyUniformity

-- Prove2me | solution 1 for GreedyUniformity.ordersSelecting_subset_firstOfThree_of_pendantLeaves
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:01:47.444301+00:00
-- url     : https://prove2.me/submissions/78bba800-ccf4-4849-9ff6-ea6ee5e364b5

module
public import Definitions.hex_08.hex_0c.Def_GreedyUniformity_Marginal
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
public import Theorems.hex_82.hex_7a.Thm_GreedyUniformity_selected_order_precedes_pendantLeaf
public import Theorems.hex_93.hex_d1.Thm_GreedyUniformity_isVertexOrder_nodup
public import Theorems.hex_74.hex_52.Thm_GreedyUniformity_mem_firstOfThreeOrders_iff
public import Theorems.hex_22.hex_d4.Thm_GreedyUniformity_mem_vertexOrders_iff
public import Theorems.hex_3d.hex_3c.Thm_GreedyUniformity_precedes_idxOf_lt


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution
    {y z x₁ x₂ : V}
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    (hx₁ : x₁ ∈ pendantLeaves G y z)
    (hx₂ : x₂ ∈ pendantLeaves G y z) :
    ordersSelecting G y ⊆ firstOfThreeOrders y x₁ x₂ := by
  intro l hl
  have hsel := Finset.mem_filter.mp hl
  have horder : IsVertexOrder l := (mem_vertexOrders_iff).1 hsel.1
  have hp₁ := selected_order_precedes_pendantLeaf G hleaf hx₁ horder hsel.2
  have hp₂ := selected_order_precedes_pendantLeaf G hleaf hx₂ horder hsel.2
  apply (mem_firstOfThreeOrders_iff).2
  exact ⟨horder,
    precedes_idxOf_lt (isVertexOrder_nodup horder) hp₁,
    precedes_idxOf_lt (isVertexOrder_nodup horder) hp₂⟩
end GreedyUniformity

-- Prove2me | solution 1 for GreedyUniformity.not_uniformFibres_of_two_pendantLeaves
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:05:20.267585+00:00
-- url     : https://prove2.me/submissions/4667fb99-3b98-402c-a2fa-9e259c2f0e04

module
public import Definitions.hex_08.hex_0c.Def_GreedyUniformity_Marginal
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
public import Theorems.hex_ff.hex_d8.Thm_GreedyUniformity_three_mul_ordersSelecting_lt_vertexOrders_of_two_pendantLeaves
public import Theorems.hex_ba.hex_6e.Thm_GreedyUniformity_maximalIndependentSetsExcluding_card_le_two_mul_containing
public import Theorems.hex_77.hex_91.Thm_GreedyUniformity_uniformFibres_implies_vertexOrders_le_three_mul_ordersSelecting


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution
    {y z x₁ x₂ : V} (hyz : G.Adj y z)
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    (hx₁ : x₁ ∈ pendantLeaves G y z)
    (hx₂ : x₂ ∈ pendantLeaves G y z)
    (hxne : x₁ ≠ x₂) :
    ¬ UniformFibres G := by
  intro hU
  have hL : (pendantLeaves G y z).Nonempty := ⟨x₁, hx₁⟩
  have hcount :=
    maximalIndependentSetsExcluding_card_le_two_mul_containing
      G hyz hleaf hL
  have hlower :=
    uniformFibres_implies_vertexOrders_le_three_mul_ordersSelecting
      G y hcount hU
  have hupper :=
    three_mul_ordersSelecting_lt_vertexOrders_of_two_pendantLeaves
      G hyz hleaf hx₁ hx₂ hxne
  omega
end GreedyUniformity

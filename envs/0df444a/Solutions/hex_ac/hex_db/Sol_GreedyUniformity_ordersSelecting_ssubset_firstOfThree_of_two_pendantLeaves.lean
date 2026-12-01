-- Prove2me | solution 1 for GreedyUniformity.ordersSelecting_ssubset_firstOfThree_of_two_pendantLeaves
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:03:28.076879+00:00
-- url     : https://prove2.me/submissions/c518edc5-321d-4632-a493-ba759ba94683

module
public import Definitions.hex_08.hex_0c.Def_GreedyUniformity_Marginal
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
public import Theorems.hex_6a.hex_ba.Thm_GreedyUniformity_ordersSelecting_subset_firstOfThree_of_pendantLeaves
public import Theorems.hex_ed.hex_3e.Thm_GreedyUniformity_exists_firstOfThree_not_selecting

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
    (hx₂ : x₂ ∈ pendantLeaves G y z) :
    ordersSelecting G y ⊂ firstOfThreeOrders y x₁ x₂ := by
  have hsub :=
    ordersSelecting_subset_firstOfThree_of_pendantLeaves G hleaf hx₁ hx₂
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨hsub, ?_⟩
  intro heq
  rcases exists_firstOfThree_not_selecting G hyz hx₁ hx₂ with
    ⟨l, hlFirst, hlNot⟩
  exact hlNot (heq ▸ hlFirst)
end GreedyUniformity

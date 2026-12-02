-- Prove2me | solution 1 for SquareMaximality.treeCount_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:31:11.978398+00:00
-- url     : https://prove2.me/submissions/82501b42-9605-49da-ab0a-ae60761c5871

import Definitions.hex_0c.hex_d2.Def_SquareMaximality_Main
import Definitions.hex_23.hex_1b.Def_SquareMaximality_Subgraphs

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph
universe u
variable {V : Type u} [Finite V]
variable {G H : SimpleGraph V}
namespace SquareMaximality
theorem _root_.solution (hGH : G ≤ H) : treeCount G ≤ treeCount H := by
  unfold treeCount
  let includeTrees :
      {T : SimpleGraph V // T ≤ G ∧ T.IsTree} →
        {T : SimpleGraph V // T ≤ H ∧ T.IsTree} :=
    fun T ↦ ⟨T.1, T.2.1.trans hGH, T.2.2⟩
  exact Nat.card_le_card_of_injective includeTrees fun T U hTU ↦ by
    apply Subtype.ext
    exact congrArg (fun X ↦ X.1) hTU
end SquareMaximality

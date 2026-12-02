-- Prove2me | solution 1 for SquareMaximality.Dual.spanningForestCount_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:12:09.037224+00:00
-- url     : https://prove2.me/submissions/045247ca-06eb-4e0c-9159-451ef6a6d6ed

import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Theorems.hex_61.hex_97.Thm_SquareMaximality_IsRectHull_card_pos


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators
namespace SquareMaximality.Dual
theorem _root_.solution {V : Type*} [Finite V]
    (G : SimpleGraph V) : 0 < spanningForestCount G := by
  rcases G.exists_isAcyclic_reachable_eq_le with ⟨F, hFG, hFacyclic, hreach⟩
  letI : Nonempty (SpanningForestType G) :=
    ⟨⟨F, hFG, hFacyclic, hreach⟩⟩
  exact Nat.card_pos
end SquareMaximality.Dual

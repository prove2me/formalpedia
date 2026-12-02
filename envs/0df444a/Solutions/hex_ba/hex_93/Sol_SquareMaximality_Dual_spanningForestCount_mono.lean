-- Prove2me | solution 1 for SquareMaximality.Dual.spanningForestCount_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:19:14.072996+00:00
-- url     : https://prove2.me/submissions/3bcfa56d-e81c-413c-b783-2dc65233b3ed

import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
section
set_option autoImplicit false
namespace SquareMaximality
namespace Dual
open scoped BigOperators
private theorem le_extendSpanningForest
    {V : Type*} [Finite V] {G G' : SimpleGraph V} (hGG' : G ≤ G')
    (F : SpanningForestType G) :
    F.1 ≤ (extendSpanningForest hGG' F).1 := by
  exact (Classical.choose_spec
    (G'.exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic
      (F.2.1.trans hGG') F.2.2.1)).1
private theorem extendSpanningForest_injective
    {V : Type*} [Finite V] {G G' : SimpleGraph V} (hGG' : G ≤ G') :
    Function.Injective (extendSpanningForest hGG') := by
  intro F K hFK
  have recover (T : SpanningForestType G) :
      (extendSpanningForest hGG' T).1 ⊓ G = T.1 := by
    have hTmax :
        Maximal (fun L : SimpleGraph V => L ≤ G ∧ L.IsAcyclic) T.1 :=
      (SimpleGraph.maximal_isAcyclic_iff_reachable_eq T.2.1 T.2.2.1).mpr
        T.2.2.2
    apply le_antisymm
    · exact hTmax.le_of_ge
        ⟨inf_le_right, (extendSpanningForest hGG' T).2.2.1.anti inf_le_left⟩
        (le_inf (le_extendSpanningForest hGG' T) T.2.1)
    · exact le_inf
        (le_extendSpanningForest hGG' T) T.2.1
  apply Subtype.ext
  rw [← recover F, ← recover K, hFK]
end Dual
end SquareMaximality
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators
namespace SquareMaximality.Dual
theorem _root_.solution
    {V : Type*} [Finite V] {G G' : SimpleGraph V} (hGG' : G ≤ G') :
    spanningForestCount G ≤ spanningForestCount G' := by
  rw [spanningForestCount, spanningForestCount]
  exact Nat.card_le_card_of_injective
    (extendSpanningForest hGG') (extendSpanningForest_injective hGG')
end SquareMaximality.Dual

-- Prove2me | solution 1 for SurjunctivityAnswer.isSurjunctive_iff_cellular
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T14:32:46.544929+00:00
-- url     : https://prove2.me/submissions/db2752df-b39b-4c15-86fb-ef0f96c4cfea

import Definitions.hex_b9.hex_41.Def_GottschalkSurjunctivity_Defs
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Topology.Constructions
import Theorems.hex_c6.hex_a8.Thm_GottschalkSurjunctivity_curtis_hedlund_lyndon

namespace SurjunctivityAnswer

theorem _root_.solution (G : Type) [Group G] :
    GottschalkSurjunctivity.IsSurjunctive G ↔
      ∀ (A : Type) [Fintype A] [Nonempty A] (τ : (G → A) → (G → A)),
        GottschalkSurjunctivity.IsCellularAutomaton G τ →
        Function.Injective τ → Function.Surjective τ := by
  constructor
  · intro h A _ _ τ hτ hinj
    letI : TopologicalSpace A := ⊥
    letI : DiscreteTopology A := ⟨rfl⟩
    obtain ⟨hc, he⟩ := (GottschalkSurjunctivity.curtis_hedlund_lyndon G A τ).2 hτ
    exact h A τ hc he hinj
  · intro h A _ _ _ _ τ hc he hinj
    exact h A τ ((GottschalkSurjunctivity.curtis_hedlund_lyndon G A τ).1 ⟨hc, he⟩) hinj


end SurjunctivityAnswer

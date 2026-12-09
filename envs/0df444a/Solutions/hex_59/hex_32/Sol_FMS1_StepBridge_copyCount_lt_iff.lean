-- Prove2me | solution 1 for FMS1.StepBridge.copyCount_lt_iff
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:12:08.862654+00:00
-- url     : https://prove2.me/submissions/d7961966-d567-48c5-8c61-42ba7c9ca32b

import Definitions.hex_2b.hex_10.Def_FMS1_StepBridge

namespace FMS1

open SimpleGraph

namespace StepBridge

variable {V : Type*}

variable [Fintype V] {W : Type*}

lemma copyCount_eq_natCard (G : SimpleGraph V) (H : SimpleGraph W) :
    G.copyCount H = Nat.card {S : G.Subgraph // Nonempty (H ≃g S.coe)} := by
  classical
  rw [copyCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

end StepBridge

open StepBridge

end FMS1

namespace FMS1.StepBridge
end FMS1.StepBridge
open FMS1 FMS1.StepBridge
open SimpleGraph
variable {V : Type*}
variable [Fintype V] {W : Type*}

theorem solution {G G' : SimpleGraph V} (h : G ≤ G') (H : SimpleGraph W) :
    G.copyCount H < G'.copyCount H ↔
      ∃ S : G'.Subgraph, Nonempty (H ≃g S.coe) ∧ ∃ u v, S.Adj u v ∧ ¬ G.Adj u v := by
  classical
  rw [copyCount_eq_natCard, copyCount_eq_natCard]
  have key : ∀ S : G.Subgraph, (S.map (Copy.ofLE G G' h).toHom).verts = S.verts ∧
      ∀ u v, (S.map (Copy.ofLE G G' h).toHom).Adj u v ↔ S.Adj u v := fun S => by
    refine ⟨?_, fun u v => ?_⟩
    · simp [Subgraph.map_verts]
    · simp [Subgraph.map_adj, Relation.Map]
  let φ : {S : G.Subgraph // Nonempty (H ≃g S.coe)} →
      {S : G'.Subgraph // Nonempty (H ≃g S.coe)} :=
    fun S => ⟨S.1.map (Copy.ofLE G G' h).toHom,
      ⟨((Copy.ofLE G G' h).isoSubgraphMap S.1).comp S.2.some⟩⟩
  have hφ : Function.Injective φ := by
    intro S T hST
    have h1 := congrArg Subtype.val hST
    apply Subtype.ext
    apply Subgraph.ext
    · have := congrArg Subgraph.verts h1
      rwa [(key _).1, (key _).1] at this
    · funext u v
      have := congrFun (congrFun (congrArg Subgraph.Adj h1) u) v
      rw [(key _).2, (key _).2] at this
      exact propext ⟨fun h => this ▸ h, fun h => this ▸ h⟩
  have himg : ∀ T, (∃ S, φ S = T) ↔ ∀ u v, T.1.Adj u v → G.Adj u v := by
    intro T
    constructor
    · rintro ⟨S, rfl⟩ u v huv
      simp only [φ] at huv
      rw [(key _).2] at huv
      exact S.1.adj_sub huv
    · intro hT
      let T' : G.Subgraph :=
        { verts := T.1.verts
          Adj := T.1.Adj
          adj_sub := fun huv => hT _ _ huv
          edge_vert := T.1.edge_vert
          symm := T.1.symm }
      refine ⟨⟨T', T.2⟩, ?_⟩
      apply Subtype.ext
      apply Subgraph.ext
      · exact (key T').1
      · funext u v
        exact propext ((key T').2 u v)
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    have hsurj : Function.Surjective φ := fun T =>
      (himg T).2 (fun u v huv => hno T.1 T.2 u v huv)
    have := Nat.card_congr (Equiv.ofBijective φ ⟨hφ, hsurj⟩)
    omega
  · rintro ⟨S, hS, u, v, huv, hn⟩
    have hns : ¬ Function.Surjective φ := fun hs => by
      obtain ⟨R, hR⟩ := hs ⟨S, hS⟩
      exact hn ((himg ⟨S, hS⟩).1 ⟨R, hR⟩ u v huv)
    have := Fintype.card_lt_of_injective_not_surjective φ hφ hns
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

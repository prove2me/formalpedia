-- Prove2me | solution 1 for Erdos111Bridge.bddAbove_hG_set
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:01:50.307623+00:00
-- url     : https://prove2.me/submissions/815a1334-6396-4b33-9782-f9b6aa0b7fa0

import Mathlib
import Definitions.hex_f8.hex_44.Def_E111_Bridge

universe u

section
open Filter Cardinal SimpleGraph Set
open scoped Cardinal


namespace FC

end FC

namespace Plasma

end Plasma

namespace Erdos111Bridge

open Plasma FC

variable {V : Type*} {G : SimpleGraph V}

/-- The empty graph is bipartite. -/
theorem bot_isBipartite {W : Type*} : (⊥ : SimpleGraph W).IsBipartite :=
  ⟨Coloring.mk (fun _ => 0) (by simp)⟩

end Erdos111Bridge

namespace Erdos111Bridge

open Plasma FC

end Erdos111Bridge
end

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Erdos111Bridge
open Plasma FC
variable {V : Type*} {G : SimpleGraph V}
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    BddAbove {k : ℕ | ∃ S : Set V, S.ncard = n ∧ bipartiteDistance (G.induce S) = k} := by
  refine ⟨n * n, ?_⟩
  rintro k ⟨S, hS, rfl⟩
  have hSfin : S.Finite := Set.finite_of_ncard_pos (by omega)
  have : Finite S := hSfin.to_subtype
  calc bipartiteDistance (G.induce S)
      ≤ ((G.induce S).edgeSet \ (⊥ : SimpleGraph S).edgeSet).ncard :=
        Nat.sInf_le ⟨⊥, bot_le, bot_isBipartite, rfl⟩
    _ ≤ (Set.univ : Set (Sym2 S)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = Nat.card (Sym2 S) := Set.ncard_univ _
    _ ≤ Nat.card (S × S) := Nat.card_le_card_of_surjective _ Sym2.mk_surjective
    _ = n * n := by rw [Nat.card_prod, Nat.card_coe_set_eq, hS]

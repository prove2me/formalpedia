-- Prove2me | solution 2 for RobertsonSeymour1991.GM10.Minimax.result_2_7
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T13:16:12.917489+00:00
-- url     : https://prove2.me/submissions/0cf513da-f2ff-4275-9c7c-c94238edf862

import Mathlib
import Definitions.hex_9b.hex_3e.Def_RobertsonSeymour1991_GM10_Minimax_Hypergraph
import Definitions.hex_cd.hex_ab.Def_RobertsonSeymour1991_GM10_Minimax_Tangle

set_option autoImplicit false

namespace RobertsonSeymour1991.GM10.Minimax

open RobertsonSeymour1991.GM10.Minimax.Hypergraph

variable {V E : Type}

lemma sep_edge (G : Hypergraph V E) (e : E) :
    IsSeparation (G.edgeSub e) (G.deleteEdges {e}) ∧
      order (G.edgeSub e) (G.deleteEdges {e}) = G.size e := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply Sub.ext
    · show G.ends e ∪ Set.univ = Set.univ; simp
    · show {e} ∪ {e}ᶜ = Set.univ; simp
  · show {e} ∩ {e}ᶜ = (∅ : Set E); simp
  · show (G.ends e ∩ Set.univ).ncard = (G.ends e).ncard; simp

lemma main27 [Finite V] [Finite E] (G : Hypergraph V E) (θ : ℕ) (hθ : 1 ≤ θ)
    (𝒯 : Set (G.Sub × G.Sub))
    (hsep : ∀ p ∈ 𝒯, Hypergraph.IsSeparation p.1 p.2 ∧ Hypergraph.order p.1 p.2 < θ)
    (hfirst : ∀ A B : G.Sub, Hypergraph.IsSeparation A B → Hypergraph.order A B < θ →
      (A, B) ∈ 𝒯 ∨ (B, A) ∈ 𝒯)
    (hsecond : ∀ p₁ ∈ 𝒯, ∀ p₂ ∈ 𝒯, ∀ p₃ ∈ 𝒯, (p₁.1.union p₂.1).union p₃.1 ≠ Hypergraph.Sub.top G) :
    G.IsTangle θ 𝒯 ↔ ∀ e : E, G.size e < θ → (G.edgeSub e, G.deleteEdges {e}) ∈ 𝒯 := by
  classical
  constructor
  · rintro ⟨_, _, _, _, hnu⟩ e he
    obtain ⟨hs, ho⟩ := sep_edge G e
    rcases hfirst _ _ hs (ho ▸ he) with h | h
    · exact h
    · exact absurd rfl (hnu _ h)
  · intro hK
    refine ⟨hθ, hsep, hfirst, hsecond, ?_⟩
    suffices H : ∀ n : ℕ, ∀ A B : G.Sub, (A, B) ∈ 𝒯 → A.verts = Set.univ →
        B.edges.ncard = n → False by
      rintro ⟨A, B⟩ hp hA
      exact H _ A B hp hA rfl
    intro n
    induction n with
    | zero =>
      intro A B hp hA hn
      obtain ⟨⟨hu, _⟩, _⟩ := hsep _ hp
      have hB : B.edges = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 hn
      have hAe : A.edges = Set.univ := by
        have := congrArg Sub.edges hu
        change A.edges ∪ B.edges = Set.univ at this
        rwa [hB, Set.union_empty] at this
      apply hsecond _ hp _ hp _ hp
      apply Sub.ext
      · show (A.verts ∪ A.verts) ∪ A.verts = Set.univ; simp [hA]
      · show (A.edges ∪ A.edges) ∪ A.edges = Set.univ; simp [hAe]
    | succ n ih =>
      intro A B hp hA hn
      obtain ⟨⟨hu, hi⟩, ho⟩ := hsep _ hp
      have hord : order A B = B.verts.ncard := by
        show (A.verts ∩ B.verts).ncard = B.verts.ncard
        rw [hA, Set.univ_inter]
      obtain ⟨f, hf⟩ : B.edges.Nonempty := by
        rw [Set.nonempty_iff_ne_empty]; intro h; rw [h] at hn; simp at hn
      have hsize : G.size f < θ := by
        have : G.size f ≤ B.verts.ncard :=
          Set.ncard_le_ncard (B.ends_subset f hf) (Set.toFinite _)
        have ho' : order A B < θ := ho
        omega
      have hKf := hK f hsize
      have hue : A.edges ∪ B.edges = Set.univ := congrArg Sub.edges hu
      let A' : G.Sub := ⟨A.verts, A.edges ∪ {f}, fun e he v _ => by rw [hA]; trivial⟩
      let B' : G.Sub := ⟨B.verts, B.edges \ {f}, fun e he => B.ends_subset e he.1⟩
      have hsep' : IsSeparation A' B' := by
        refine ⟨?_, ?_⟩
        · apply Sub.ext
          · show A.verts ∪ B.verts = Set.univ; simp [hA]
          · show (A.edges ∪ {f}) ∪ (B.edges \ {f}) = Set.univ
            rw [Set.eq_univ_iff_forall]; intro x
            have hx : x ∈ A.edges ∪ B.edges := by rw [hue]; trivial
            by_cases hxf : x = f
            · simp [hxf]
            · rcases hx with h | h <;> simp [h, hxf]
        · show (A.edges ∪ {f}) ∩ (B.edges \ {f}) = ∅
          rw [Set.eq_empty_iff_forall_notMem]
          rintro x ⟨h1 | h1, h2, h3⟩
          · have : x ∈ A.edges ∩ B.edges := ⟨h1, h2⟩
            rw [hi] at this; exact this
          · exact h3 h1
      have hord' : order A' B' < θ := by
        show (A.verts ∩ B.verts).ncard < θ
        exact ho
      rcases hfirst A' B' hsep' hord' with h | h
      · exact ih A' B' h hA (by
          show (B.edges \ {f}).ncard = n
          rw [Set.ncard_sdiff_singleton_of_mem hf, hn]; rfl)
      · apply hsecond _ h _ hp _ hKf
        apply Sub.ext
        · show (B.verts ∪ A.verts) ∪ G.ends f = Set.univ; simp [hA]
        · show ((B.edges \ {f}) ∪ A.edges) ∪ {f} = Set.univ
          rw [Set.eq_univ_iff_forall]; intro x
          have hx : x ∈ A.edges ∪ B.edges := by rw [hue]; trivial
          by_cases hxf : x = f
          · simp [hxf]
          · rcases hx with h | h <;> simp [h, hxf]

end RobertsonSeymour1991.GM10.Minimax

open RobertsonSeymour1991.GM10.Minimax in
theorem solution {V E : Type} [Finite V] [Finite E] (G : Hypergraph V E) (θ : ℕ) (hθ : 1 ≤ θ)
    (𝒯 : Set (G.Sub × G.Sub))
    (hsep : ∀ p ∈ 𝒯, Hypergraph.IsSeparation p.1 p.2 ∧ Hypergraph.order p.1 p.2 < θ)
    (hfirst : ∀ A B : G.Sub, Hypergraph.IsSeparation A B → Hypergraph.order A B < θ →
      (A, B) ∈ 𝒯 ∨ (B, A) ∈ 𝒯)
    (hsecond : ∀ p₁ ∈ 𝒯, ∀ p₂ ∈ 𝒯, ∀ p₃ ∈ 𝒯, (p₁.1.union p₂.1).union p₃.1 ≠ Hypergraph.Sub.top G) :
    G.IsTangle θ 𝒯 ↔ ∀ e : E, G.size e < θ → (G.edgeSub e, G.deleteEdges {e}) ∈ 𝒯 :=
  main27 G θ hθ 𝒯 hsep hfirst hsecond

#print axioms solution

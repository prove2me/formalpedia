-- Prove2me | solution 1 for RobertsonSeymour1991.GM10.Minimax.result_2_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:30:24.406029+00:00
-- url     : https://prove2.me/submissions/8c73d536-aff6-4b3a-b11d-3730ec56cc0a

import Mathlib
import Definitions.hex_9b.hex_3e.Def_RobertsonSeymour1991_GM10_Minimax_Hypergraph
import Definitions.hex_cd.hex_ab.Def_RobertsonSeymour1991_GM10_Minimax_Tangle

open RobertsonSeymour1991.GM10.Minimax

namespace RS27

variable {V E : Type} {G : Hypergraph V E}

/-- (2.2) from the first two tangle axioms only. -/
theorem union_mem (θ : ℕ) (𝒯 : Set (G.Sub × G.Sub))
    (hsep : ∀ p ∈ 𝒯, Hypergraph.IsSeparation p.1 p.2 ∧ Hypergraph.order p.1 p.2 < θ)
    (hfirst : ∀ A B : G.Sub, Hypergraph.IsSeparation A B → Hypergraph.order A B < θ →
      (A, B) ∈ 𝒯 ∨ (B, A) ∈ 𝒯)
    (hsecond : ∀ p₁ ∈ 𝒯, ∀ p₂ ∈ 𝒯, ∀ p₃ ∈ 𝒯, (p₁.1.union p₂.1).union p₃.1 ≠ Hypergraph.Sub.top G)
    (A B A' B' : G.Sub) (h₁ : (A, B) ∈ 𝒯) (h₂ : (A', B') ∈ 𝒯)
    (hord : Hypergraph.order (A.union A') (B.inter B') < θ) :
    (A.union A', B.inter B') ∈ 𝒯 := by
  obtain ⟨⟨hU, hD⟩, -⟩ := hsep _ h₁
  obtain ⟨⟨hU', hD'⟩, -⟩ := hsep _ h₂
  have hVU : A.verts ∪ B.verts = Set.univ := congrArg Hypergraph.Sub.verts hU
  have hEU : A.edges ∪ B.edges = Set.univ := congrArg Hypergraph.Sub.edges hU
  have hVU' : A'.verts ∪ B'.verts = Set.univ := congrArg Hypergraph.Sub.verts hU'
  have hEU' : A'.edges ∪ B'.edges = Set.univ := congrArg Hypergraph.Sub.edges hU'
  have htop : (A.union A').union (B.inter B') = Hypergraph.Sub.top G := by
    ext x
    · simp only [Hypergraph.Sub.union, Hypergraph.Sub.inter, Hypergraph.Sub.top, Set.mem_union,
        Set.mem_inter_iff, Set.mem_univ, iff_true]
      have h1 : x ∈ A.verts ∪ B.verts := hVU ▸ Set.mem_univ x
      have h2 : x ∈ A'.verts ∪ B'.verts := hVU' ▸ Set.mem_univ x
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> tauto
    · simp only [Hypergraph.Sub.union, Hypergraph.Sub.inter, Hypergraph.Sub.top, Set.mem_union,
        Set.mem_inter_iff, Set.mem_univ, iff_true]
      have h1 : x ∈ A.edges ∪ B.edges := hEU ▸ Set.mem_univ x
      have h2 : x ∈ A'.edges ∪ B'.edges := hEU' ▸ Set.mem_univ x
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> tauto
  have hdisj : (A.union A').edges ∩ (B.inter B').edges = ∅ := by
    ext x
    simp only [Hypergraph.Sub.union, Hypergraph.Sub.inter, Set.mem_union, Set.mem_inter_iff,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx | hx, hb, hb'⟩
    · exact (Set.eq_empty_iff_forall_notMem.mp hD) x ⟨hx, hb⟩
    · exact (Set.eq_empty_iff_forall_notMem.mp hD') x ⟨hx, hb'⟩
  rcases hfirst _ _ ⟨htop, hdisj⟩ hord with h | h
  · exact h
  · exact absurd (by simpa [Hypergraph.Sub.union] using htop)
      (hsecond _ h₁ _ h₂ _ h)

end RS27

theorem solution {V E : Type} [Finite V] [Finite E]
    (G : RobertsonSeymour1991.GM10.Minimax.Hypergraph V E) (θ : ℕ) (hθ : 1 ≤ θ)
    (𝒯 : Set (G.Sub × G.Sub))
    (hsep : ∀ p ∈ 𝒯, RobertsonSeymour1991.GM10.Minimax.Hypergraph.IsSeparation p.1 p.2 ∧
      RobertsonSeymour1991.GM10.Minimax.Hypergraph.order p.1 p.2 < θ)
    (hfirst : ∀ A B : G.Sub, RobertsonSeymour1991.GM10.Minimax.Hypergraph.IsSeparation A B →
      RobertsonSeymour1991.GM10.Minimax.Hypergraph.order A B < θ → (A, B) ∈ 𝒯 ∨ (B, A) ∈ 𝒯)
    (hsecond : ∀ p₁ ∈ 𝒯, ∀ p₂ ∈ 𝒯, ∀ p₃ ∈ 𝒯,
      (p₁.1.union p₂.1).union p₃.1 ≠ RobertsonSeymour1991.GM10.Minimax.Hypergraph.Sub.top G) :
    G.IsTangle θ 𝒯 ↔ ∀ e : E, G.size e < θ → (G.edgeSub e, G.deleteEdges {e}) ∈ 𝒯 := by
  classical
  constructor
  · rintro ⟨-, -, -, -, h5⟩ e he
    have hs : Hypergraph.IsSeparation (G.edgeSub e) (G.deleteEdges {e}) := by
      refine ⟨?_, ?_⟩
      · ext x <;> simp [Hypergraph.Sub.union, Hypergraph.edgeSub, Hypergraph.deleteEdges,
          Hypergraph.Sub.top]
      · ext x; simp [Hypergraph.edgeSub, Hypergraph.deleteEdges]
    have ho : Hypergraph.order (G.edgeSub e) (G.deleteEdges {e}) < θ := by
      simpa [Hypergraph.order, Hypergraph.edgeSub, Hypergraph.deleteEdges, Hypergraph.size]
        using he
    rcases hfirst _ _ hs ho with h | h
    · exact h
    · exact absurd rfl (h5 _ h)
  · intro hK
    refine ⟨hθ, hsep, hfirst, hsecond, ?_⟩
    rintro ⟨A, B⟩ hAB hA
    obtain ⟨⟨hU, -⟩, hord⟩ := hsep _ hAB
    simp only at hA hU hord
    have hEU : A.edges ∪ B.edges = Set.univ := congrArg Hypergraph.Sub.edges hU
    have hordB : B.verts.ncard < θ := by
      simpa [Hypergraph.order, hA] using hord
    let X : Set E → G.Sub := fun S => ⟨Set.univ, A.edges ∪ S, fun _ _ _ _ => trivial⟩
    let Y : Set E → G.Sub := fun S =>
      ⟨B.verts, B.edges \ S, fun e he => B.ends_subset e he.1⟩
    have key : ∀ S : Finset E, (S : Set E) ⊆ B.edges → (X S, Y S) ∈ 𝒯 := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        have hX : X (∅ : Finset E) = A := by
          ext x <;> simp [X, hA]
        have hY : Y (∅ : Finset E) = B := by
          ext x <;> simp [Y]
        rw [hX, hY]; exact hAB
      | insert e S _ ih =>
        intro hS
        have heB : e ∈ B.edges := hS (by simp)
        have hS' : (S : Set E) ⊆ B.edges := fun x hx => hS (by simp [hx])
        have hsize : G.size e < θ :=
          lt_of_le_of_lt (Set.ncard_le_ncard (B.ends_subset e heB) (Set.toFinite _)) hordB
        have h := RS27.union_mem θ 𝒯 hsep hfirst hsecond _ _ _ _ (ih hS') (hK e hsize)
          (by simpa [Hypergraph.order, Hypergraph.Sub.union, Hypergraph.Sub.inter, X, Y,
            Hypergraph.deleteEdges] using hordB)
        have hX : (X S).union (G.edgeSub e) = X ↑(insert e S) := by
          ext x
          · simp [X, Hypergraph.Sub.union]
          · simp [X, Hypergraph.Sub.union, Hypergraph.edgeSub]
        have hY : (Y S).inter (G.deleteEdges {e}) = Y ↑(insert e S) := by
          ext x
          · simp [Y, Hypergraph.Sub.inter, Hypergraph.deleteEdges]
          · simp [Y, Hypergraph.Sub.inter, Hypergraph.deleteEdges]; tauto
        rw [hX, hY] at h; exact h
    have hfin := key (Set.toFinite B.edges).toFinset (by simp)
    apply hsecond _ hfin _ hfin _ hfin
    ext x
    · simp [X, Hypergraph.Sub.union, Hypergraph.Sub.top]
    · have : x ∈ A.edges ∪ B.edges := hEU ▸ Set.mem_univ x
      simp [X, Hypergraph.Sub.union, Hypergraph.Sub.top]
      tauto

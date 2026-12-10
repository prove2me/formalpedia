-- Prove2me | solution 1 for OneTwoThree.Weighting.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T02:47:43.20656+00:00
-- url     : https://prove2.me/submissions/803cfe9d-e383-4224-9b74-9ab8ab09cbc3

import Mathlib
import Definitions.hex_e6.hex_4f.Def_OneTwoThree_Weighting_Setting
import Theorems.hex_02.hex_c9.Thm_OneTwoThree_Weighting_connected_case

open Finset SimpleGraph OneTwoThree.Weighting

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : NoK2Component G) :
    ∃ ω : Sym2 V → ℕ, IsWeighting G 3 ω ∧ IsVertexColoring G ω := by
  classical
  have hcomp : ∀ C : G.ConnectedComponent,
      ∃ ωC : Sym2 C → ℕ,
        IsWeighting C.toSimpleGraph 3 ωC ∧ IsVertexColoring C.toSimpleGraph ωC := by
    intro C
    have hC_conn : C.toSimpleGraph.Connected := C.connected_toSimpleGraph
    by_cases hcard3 : 3 ≤ Fintype.card C
    · exact OneTwoThree.Weighting.connected_case C.toSimpleGraph hC_conn hcard3
    · by_cases hcard2 : Fintype.card C = 2
      · exfalso
        let e : C ≃ Fin 2 := Fintype.equivFinOfCardEq hcard2
        have htop : ∀ u v : C, u ≠ v → C.toSimpleGraph.Adj u v := by
          intro u v huv
          obtain ⟨p⟩ := hC_conn u v
          cases p with
          | nil => exact absurd rfl huv
          | @cons _ w _ huw q =>
            by_cases hwv : w = v
            · exact hwv ▸ huw
            · exfalso
              have hne1 : u ≠ w := huw.ne
              have h3 : 3 ≤ Fintype.card C := by
                have hsub : ({u, v, w} : Finset C).card = 3 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hwv)]
                  simp [huv, hne1]
                calc
                  3 = ({u, v, w} : Finset C).card := hsub.symm
                  _ ≤ Finset.univ.card := Finset.card_le_univ _
                  _ = Fintype.card C := Finset.card_univ
              omega
        have hiso : C.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2)) :=
          { toEquiv := e
            map_rel_iff' := by
              intro a b
              simp only [SimpleGraph.top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
              exact ⟨fun h => htop a b h, fun h => h.ne⟩ }
        exact (hG C).false hiso
      · have hcard1 : Fintype.card C ≤ 1 := by omega
        have hno_adj : ∀ u v : C, ¬ C.toSimpleGraph.Adj u v := fun u v huv => by
          have : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp hcard1
          exact huv.ne (Subsingleton.elim u v)
        exact ⟨fun _ => 1, fun _ _ => by simp, fun u v huv => absurd huv (hno_adj u v)⟩
  choose ωC hωC_wt hωC_col using hcomp
  let wPair : V → V → ℕ := fun u v =>
    if h : G.connectedComponentMk u = G.connectedComponentMk v then
      ωC (G.connectedComponentMk u) s(⟨u, rfl⟩, ⟨v, h.symm⟩)
    else 2
  have hwPair_symm : ∀ u v : V, wPair u v = wPair v u := fun u v => by
    dsimp only [wPair]
    by_cases h : G.connectedComponentMk u = G.connectedComponentMk v
    · rw [dif_pos h, dif_pos h.symm]
      have : ∀ (C₁ C₂ : G.ConnectedComponent) (hC : C₁ = C₂) (hu₁ : u ∈ C₁) (hv₁ : v ∈ C₁)
          (hu₂ : u ∈ C₂) (hv₂ : v ∈ C₂),
          ωC C₁ s(⟨u, hu₁⟩, ⟨v, hv₁⟩) = ωC C₂ s(⟨v, hv₂⟩, ⟨u, hu₂⟩) := by
        intro C₁ C₂ hC; subst hC; intro _ _ _ _; rw [Sym2.eq_swap]
      exact this _ _ h rfl h.symm h rfl
    · rw [dif_neg h, dif_neg (Ne.symm h)]
  let ω : Sym2 V → ℕ := Sym2.lift ⟨wPair, hwPair_symm⟩
  have hwdeg_eq : ∀ u : V, wdeg G ω u =
      wdeg (G.connectedComponentMk u).toSimpleGraph (ωC (G.connectedComponentMk u)) ⟨u, rfl⟩ := by
    intro u
    let C := G.connectedComponentMk u
    unfold wdeg
    refine Finset.sum_bij
      (fun w hw => ⟨w, (SimpleGraph.ConnectedComponent.eq.mpr ((G.mem_neighborFinset u w).mp hw).reachable).symm⟩)
      ?_ (fun _ _ _ _ h => congr_arg Subtype.val h) ?_ ?_
    · intro w hw
      rw [G.mem_neighborFinset] at hw
      exact (C.toSimpleGraph.mem_neighborFinset ⟨u, rfl⟩ _).mpr hw
    · intro x hx
      rw [C.toSimpleGraph.mem_neighborFinset] at hx
      exact ⟨x.1, (G.mem_neighborFinset u x.1).mpr hx, Subtype.ext rfl⟩
    · intro w hw
      have hcomp_eq : G.connectedComponentMk u = G.connectedComponentMk w :=
        SimpleGraph.ConnectedComponent.eq.mpr ((G.mem_neighborFinset u w).mp hw).reachable
      change wPair u w = _
      simp only [wPair, hcomp_eq, ↓reduceDIte]
  refine ⟨ω, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeSet.mp he
    have hcomp_eq : G.connectedComponentMk u = G.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
    change wPair u v ∈ Finset.Icc 1 3
    simp only [wPair, hcomp_eq, ↓reduceDIte]
    exact hωC_wt (G.connectedComponentMk u) _ ((G.connectedComponentMk u).toSimpleGraph.mem_edgeSet.mpr hadj)
  · intro u v huv
    rw [hwdeg_eq u, hwdeg_eq v]
    have hcomp_eq : G.connectedComponentMk u = G.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.eq.mpr huv.reachable
    have hcol := hωC_col (G.connectedComponentMk u) ⟨u, rfl⟩ ⟨v, hcomp_eq.symm⟩ huv
    have : ∀ (C₁ C₂ : G.ConnectedComponent) (hC : C₁ = C₂) (hv₁ : v ∈ C₁) (hv₂ : v ∈ C₂),
        wdeg C₁.toSimpleGraph (ωC C₁) ⟨v, hv₁⟩ = wdeg C₂.toSimpleGraph (ωC C₂) ⟨v, hv₂⟩ := by
      intro C₁ C₂ hC; subst hC; intro _ _; rfl
    rw [← this _ _ hcomp_eq hcomp_eq.symm rfl]
    exact hcol

-- Prove2me | solution 1 for ProcNetStab.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:46:02.795855+00:00
-- url     : https://prove2.me/submissions/2f51a202-c1ed-4e8a-b91c-f65bf95e7e67

import Mathlib
import Definitions.hex_35.hex_f3.Def_ProcNetStab_Supplement_WeightedRationalizable
import Definitions.hex_2c.hex_c1.Def_ProcNetStab_Supplement_WeightedRationalizableStrict
import Definitions.hex_71.hex_c1.Def_ProcNetStab_Supplement_WeightedKWARPS

universe u

open ProcNetStab
open ProcNetStab.Supplement

/-- **Theorem 2, refuted** (Chiong, Qi, *Stability of Procurement Networks* (authors' manuscript,
2025), Theorem 2, p.20): the printed claim "a network `g` is rationalizable as (weighted) pairwise
stable with preferences that satisfy (weighted) `k`-anonymity if and only if `g` satisfies
(Weighted-)`k`-WARPS" fails under each reading of Definition 5.1. The three clauses:

1. With Definition 5.1 as printed (condition 2 an implication), **every** weighted network, on
   every node type, with every type map and every `k`, is rationalizable (constant utilities do it).
2. For every `k` there is a weighted network on four untyped nodes that violates
   Weighted-`k`-WARPS (two disjoint links of weights `1/2` and `1/4`, a reduced form of the
   example of Figure 8, p.20). With clause 1, the "only if" direction fails for every `k` under the
   printed Definition 5.1.
3. With the strict reading of condition 2 used in Appendix A.7.1 (`WeightedPairwiseStableStrict`),
   there is a weighted network on five nodes, untyped, that satisfies Weighted-`1`-WARPS but is not
   rationalizable (the 0/1-weighted network with links `{01, 03, 24}`): the "if" direction fails.

**Formalization Note** Nodes are `Fin 4` and `Fin 5` in clauses 2 and 3, untyped (`T = Unit`).
Weighted `≃k` is the base mission's `KIso` on unweighted networks `B(·)`. -/
theorem solution :
    (∀ (V T : Type u) (L : V → T) (g : WeightedNet V) (k : ℕ), WeightedRationalizable L g k) ∧
    (∀ k : ℕ, ∃ g : WeightedNet (Fin 4), ¬ WeightedKWARPS (fun _ : Fin 4 => ()) g k) ∧
    (∃ g : WeightedNet (Fin 5), WeightedKWARPS (fun _ : Fin 5 => ()) g 1 ∧
      ¬ WeightedRationalizableStrict (fun _ : Fin 5 => ()) g 1) := by
        have mkIso : ∀ (V : Type) (h h' : SimpleGraph V) (k : ℕ) (i i' : V) (τ : V ≃ V), τ i = i' →
            (∀ v, h.edist i v ≤ k ↔ h'.edist i' (τ v) ≤ k) →
            (∀ v w, h.edist i v ≤ k → h.edist i w ≤ k → (h'.Adj (τ v) (τ w) ↔ h.Adj v w)) →
            ∃ σ : kNbhd h k i ≃g kNbhd h' k i', (σ ⟨i, mem_ball_self h k i⟩ : V) = i' := by
          intro V h h' k i i' τ hi hmem hadj
          refine ⟨{ toEquiv := τ.subtypeEquiv (fun v => hmem v), map_rel_iff' := ?_ }, ?_⟩
          · rintro ⟨a, ha⟩ ⟨b, hb⟩
            exact hadj a b ha hb
          · exact hi
        have edist_aut : ∀ (V : Type) (G : SimpleGraph V) (τ : V ≃ V),
            (∀ a b, G.Adj (τ a) (τ b) ↔ G.Adj a b) → ∀ a b, G.edist (τ a) (τ b) = G.edist a b := by
          intro V G τ hτ
          have le : ∀ (f : V → V), (∀ a b, G.Adj a b → G.Adj (f a) (f b)) →
              ∀ a b, G.edist (f a) (f b) ≤ G.edist a b := by
            intro f hf a b
            by_cases htop : G.edist a b = ⊤
            · rw [htop]; exact le_top
            · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top htop
              let φ : G →g G := ⟨f, fun {x y} hxy => hf x y hxy⟩
              calc G.edist (f a) (f b) ≤ (p.map φ).length := SimpleGraph.edist_le _
                _ = G.edist a b := by rw [SimpleGraph.Walk.length_map, hp]
          intro a b
          apply le_antisymm (le τ (fun x y hxy => (hτ x y).mpr hxy) a b)
          have h2 := le τ.symm (fun x y hxy => by
            rw [← hτ]; simpa using hxy) (τ a) (τ b)
          simpa using h2
        have wext : ∀ (V : Type) (a b : WeightedNet V), a.W = b.W → a = b := by
          intro V a b h
          cases a; cases b; cases h; rfl
        refine ⟨?_, ?_, ?_⟩
        · intro V T L g k
          refine ⟨fun _ _ => 0, ?_, ?_⟩
          · intro i i' j j' h h' x y _ _ _ _ _ hlt; exact absurd hlt (lt_irrefl _)
          · intro i j _; exact ⟨fun _ _ => le_refl _, fun _ _ hlt => absurd hlt (lt_irrefl _)⟩
        · intro k
          let M : Fin 4 → Fin 4 → ℝ := ![![0, 1/2, 0, 0], ![1/2, 0, 0, 0], ![0, 0, 0, 1/4], ![0, 0, 1/4, 0]]
          let g : WeightedNet (Fin 4) :=
            { W := M
              symm := by intro a b; fin_cases a <;> fin_cases b <;> simp [M]
              diag := by intro a; fin_cases a <;> simp [M]
              nonneg := by intro a b; fin_cases a <;> fin_cases b <;> norm_num [M]
              le_one := by intro a b; fin_cases a <;> fin_cases b <;> norm_num [M] }
          refine ⟨g, ?_⟩
          intro hW
          apply hW
          let τ : Fin 4 ≃ Fin 4 := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
          have hτ : ∀ a b, (support g).Adj (τ a) (τ b) ↔ (support g).Adj a b := by
            intro a b; fin_cases a <;> fin_cases b <;> simp [support, g, M, τ]
          have hne : g.W 2 3 ≠ 0 := by simp [g, M]
          have kiso : ∀ i, KIso (fun _ : Fin 4 => ()) (support g) k i (support g) (τ i) (support g) := by
            intro i
            obtain ⟨σ, hσ⟩ := mkIso (Fin 4) (support g) (support g) k i (τ i) τ rfl
              (fun v => by rw [edist_aut _ _ τ hτ]) (fun v w _ _ => hτ v w)
            exact ⟨Or.inl rfl, Or.inl rfl, σ, hσ, fun _ => rfl⟩
          refine ⟨0, 1, 2, 3, by norm_num [g, M], by decide, by show (1/4:ℝ) < 1/2; norm_num, ?_, ?_⟩ <;> rw [if_neg hne]
          · exact kiso 0
          · exact kiso 1
        · have mk1 : ∀ (G : SimpleGraph (Fin 5)) (h h' : SimpleGraph (Fin 5)) (i i' : Fin 5)
              (τ : Fin 5 ≃ Fin 5), IsAdjacentNet G h → IsAdjacentNet G h' → τ i = i' →
              (∀ v, (h.Adj i v ∨ i = v) ↔ (h'.Adj i' (τ v) ∨ i' = τ v)) →
              (∀ v w, (h.Adj i v ∨ i = v) → (h.Adj i w ∨ i = w) → (h'.Adj (τ v) (τ w) ↔ h.Adj v w)) →
              KIso (fun _ : Fin 5 => ()) G 1 i h i' h' := by
            intro G h h' i i' τ hG hG' hi hm ha
            obtain ⟨σ, hσ⟩ := mkIso _ h h' 1 i i' τ hi
              (fun v => by
                rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq,
                  SimpleGraph.edist_le_one_iff_adj_or_eq]
                exact hm v)
              (fun v w hv hw => by
                rw [Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq] at hv hw
                exact ha v w hv hw)
            exact ⟨hG, hG', σ, hσ, fun _ => rfl⟩
          have clip1 : clipWeight 1 = 1 := by norm_num [clipWeight]
          have clip0 : clipWeight 0 = 0 := by norm_num [clipWeight]
          have sw_sw : ∀ (G : WeightedNet (Fin 5)) c d x y,
              setWeight (setWeight G c d x) c d y = setWeight G c d y := by
            intro G c d x y
            apply wext; funext a b
            simp only [setWeight]
            split_ifs <;> rfl
          have sw_swap : ∀ (G : WeightedNet (Fin 5)) c d x, setWeight G d c x = setWeight G c d x := by
            intro G c d x
            apply wext; funext a b
            simp only [setWeight, Sym2.eq_swap (a := d) (b := c)]
            split_ifs <;> rfl
          have sw_self : ∀ (G : WeightedNet (Fin 5)) c d x, G.W c d = clipWeight x →
              setWeight G c d x = G := by
            intro G c d x hcd
            apply wext; funext a b
            simp only [setWeight]
            split_ifs with h
            · rcases Sym2.eq_iff.mp h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hcd.symm
              · rw [G.symm]; exact hcd.symm
            · rfl
          obtain ⟨g, hg⟩ : ∃ g : WeightedNet (Fin 5), ∀ a b, g.W a b =
              if s(a,b) = s(0,1) ∨ s(a,b) = s(0,3) ∨ s(a,b) = s(2,4) then 1 else 0 := by
            refine ⟨⟨fun a b => if s(a,b) = s(0,1) ∨ s(a,b) = s(0,3) ∨ s(a,b) = s(2,4) then 1 else 0,
              ?_, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
            · intro a b; simp only [Sym2.eq_swap (a := a)]
            · intro a; split_ifs with h
              · exfalso; revert h; revert a; decide
              · rfl
            · intro a b; split_ifs <;> norm_num
            · intro a b; split_ifs <;> norm_num
          have hB : ∀ a b, (support g).Adj a b ↔
              (a ≠ b ∧ (s(a,b) = s(0,1) ∨ s(a,b) = s(0,3) ∨ s(a,b) = s(2,4))) := by
            intro a b
            show a ≠ b ∧ 0 < g.W a b ↔ _
            rw [hg]
            split_ifs with h
            · exact ⟨fun hh => ⟨hh.1, h⟩, fun hh => ⟨hh.1, one_pos⟩⟩
            · exact ⟨fun hh => absurd hh.2 (lt_irrefl _), fun hh => absurd hh.2 h⟩
          have hS1 : ∀ c d a b, (support (setWeight g c d 1)).Adj a b ↔
              (a ≠ b ∧ (s(a,b) = s(c,d) ∨ s(a,b) = s(0,1) ∨ s(a,b) = s(0,3) ∨ s(a,b) = s(2,4))) := by
            intro c d a b
            change a ≠ b ∧ 0 < (setWeight g c d 1).W a b ↔ _
            simp only [setWeight]
            rw [clip1, hg]
            split_ifs with h1 h2
            · exact ⟨fun hh => ⟨hh.1, Or.inl h1.2⟩, fun hh => ⟨hh.1, one_pos⟩⟩
            · exact ⟨fun hh => ⟨hh.1, Or.inr h2⟩, fun hh => ⟨hh.1, one_pos⟩⟩
            · exact ⟨fun hh => absurd hh.2 (lt_irrefl _),
                fun hh => hh.2.elim (fun hq => (h1 ⟨hh.1, hq⟩).elim) (fun hp => (h2 hp).elim)⟩
          have hS0 : ∀ c d a b, (support (setWeight g c d 0)).Adj a b ↔
              (a ≠ b ∧ ¬ s(a,b) = s(c,d) ∧ (s(a,b) = s(0,1) ∨ s(a,b) = s(0,3) ∨ s(a,b) = s(2,4))) := by
            intro c d a b
            change a ≠ b ∧ 0 < (setWeight g c d 0).W a b ↔ _
            simp only [setWeight]
            rw [clip0, hg]
            split_ifs with h1 h2
            · exact ⟨fun hh => absurd hh.2 (lt_irrefl _), fun hh => absurd h1.2 hh.2.1⟩
            · exact ⟨fun hh => ⟨hh.1, fun hq => h1 ⟨hh.1, hq⟩, h2⟩, fun hh => ⟨hh.1, one_pos⟩⟩
            · exact ⟨fun hh => absurd hh.2 (lt_irrefl _), fun hh => absurd hh.2.2 h2⟩
          have mem1 : ∀ (h : SimpleGraph (Fin 5)) (x v : Fin 5), h.Adj x v → v ∈ ball h 1 x := by
            intro h x v hv
            show h.edist x v ≤ ((1:ℕ):ℕ∞)
            rw [Nat.cast_one]
            exact SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl hv)
          refine ⟨g, ?_, ?_⟩
          · rintro ⟨i, j, i', j', hij, hne, hlt, hK1, hK2⟩
            have hW01 : ∀ a b, g.W a b = 0 ∨ g.W a b = 1 := by
              intro a b; rw [hg]; split_ifs
              · exact Or.inr rfl
              · exact Or.inl rfl
            have hz : g.W i' j' = 0 := by
              rcases hW01 i' j' with h | h
              · exact h
              · have := g.le_one i j; rw [h] at hlt; linarith
            rw [if_pos hz] at hK1 hK2
            have hBij : (support g).Adj i j :=
              ⟨fun h => by subst h; rw [g.diag] at hij; exact lt_irrefl _ hij, hij⟩
            have hnB : ¬ (support g).Adj i' j' := fun h => by
              have := h.2; rw [hz] at this; exact lt_irrefl _ this
            have key : ∀ (h h' : SimpleGraph (Fin 5)) (x x' a b : Fin 5),
                KIso (fun _ : Fin 5 => ()) (support g) 1 x h x' h' → h'.Adj x' a → h'.Adj x' b →
                a ≠ b → ∃ c d, h.Adj x c ∧ h.Adj x d ∧ c ≠ d := by
              rintro h h' x x' a b ⟨-, -, σ, hσ, -⟩ ha hb hab
              have hr : σ ⟨x, mem_ball_self h 1 x⟩ = ⟨x', mem_ball_self h' 1 x'⟩ := Subtype.ext hσ
              have hr' : σ.symm ⟨x', mem_ball_self h' 1 x'⟩ = ⟨x, mem_ball_self h 1 x⟩ := by
                rw [← hr]; simp
              have hA : (kNbhd h' 1 x').Adj ⟨x', mem_ball_self h' 1 x'⟩ ⟨a, mem1 h' x' a ha⟩ := ha
              have hBb : (kNbhd h' 1 x').Adj ⟨x', mem_ball_self h' 1 x'⟩ ⟨b, mem1 h' x' b hb⟩ := hb
              have hA2 := σ.symm.map_adj_iff.mpr hA
              have hB2 := σ.symm.map_adj_iff.mpr hBb
              rw [hr'] at hA2 hB2
              refine ⟨(σ.symm ⟨a, mem1 h' x' a ha⟩ : Fin 5), (σ.symm ⟨b, mem1 h' x' b hb⟩ : Fin 5),
                hA2, hB2, ?_⟩
              intro hcd
              have := σ.symm.injective (Subtype.ext hcd)
              exact hab (congrArg Subtype.val this)
            obtain ⟨nb, hnbB⟩ : ∃ nb : Fin 5 → Fin 5, ∀ y, (support g).Adj y (nb y) :=
              ⟨![1, 0, 4, 0, 2], by intro y; rw [hB]; revert y; decide⟩
            have deg1 : ∀ x c d, x ≠ 0 → (support g).Adj x c → (support g).Adj x d → c = d := by
              simp only [hB]; decide
            by_cases hi0 : i = 0
            · have hj0 : j ≠ 0 := fun h => hBij.1 (hi0.trans h.symm)
              obtain ⟨c, d, hc, hd, hcd⟩ := key _ _ j j' i' (nb j') hK2
                (Or.inr (by rw [SimpleGraph.edge_adj]; exact ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩)) (Or.inl (hnbB j'))
                (fun h => hnB (by rw [h]; exact (hnbB j').symm))
              exact hcd (deg1 j c d hj0 hc hd)
            · obtain ⟨c, d, hc, hd, hcd⟩ := key _ _ i i' j' (nb i') hK1
                (Or.inr (by rw [SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)) (Or.inl (hnbB i'))
                (fun h => hnB (by rw [h]; exact hnbB i'))
              exact hcd (deg1 i c d hi0 hc hd)
          · rintro ⟨u, hanon, hst⟩
            have e1 : setWeight (setWeight g 1 2 1) 1 2 0 = g := by
              rw [sw_sw]; apply sw_self; rw [hg, clip0, if_neg (by decide)]
            have e2 : setWeight (setWeight g 1 2 1) 2 1 0 = g := by rw [sw_swap, e1]
            have e3 : setWeight (setWeight g 1 2 1) 1 2 1 = setWeight g 1 2 1 := sw_sw _ _ _ _ _
            have e4 : setWeight (setWeight g 1 2 1) 2 1 1 = setWeight g 1 2 1 := by rw [sw_swap, e3]
            have e5 : setWeight g 0 3 1 = g := by
              apply sw_self; rw [hg, clip1, if_pos (by decide)]
            have adj12 : IsAdjacentNet (support g) (support (setWeight g 1 2 1)) := by
              refine Or.inr (Or.inl ⟨1, 2, by decide, by rw [hB]; decide, ?_⟩)
              ext a b
              simp only [addLink, SimpleGraph.sup_adj, SimpleGraph.edge_adj, hB, hS1]
              revert a b; decide
            have adj03 : IsAdjacentNet (support g) (support (setWeight g 0 3 0)) := by
              refine Or.inr (Or.inr ⟨0, 3, by rw [hB]; decide, ?_⟩)
              ext a b
              simp only [delLink, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, hB, hS0]
              revert a b; decide
            have hs12 := (hst 1 2 (by decide)).2 1
              ⟨by rw [hg, if_neg (by decide)]; norm_num, le_refl _⟩
            have hs03 := (hst 0 3 (by decide)).1 0 ⟨le_refl _, by rw [hg, if_pos (by decide)]; norm_num⟩
            rcases hs12 with h1 | h2
            · have K1 : KIso (fun _ : Fin 5 => ()) (support g) 1 1 (support (setWeight g 1 2 1)) 0
                  (support g) :=
                mk1 _ _ _ 1 0 ⟨![1, 0, 3, 2, 4], ![1, 0, 3, 2, 4], by decide, by decide⟩
                  adj12 (Or.inl rfl) rfl
                  (by simp only [hS1, hB]; decide) (by simp only [hS1, hB]; decide)
              have K2 : KIso (fun _ : Fin 5 => ()) (support g) 1 1
                  (support (setWeight (setWeight g 1 2 1) 1 2 0 )) 0
                  (support (setWeight g 0 3 0)) := by
                rw [e1]
                exact
                mk1 _ _ _ 1 0 ⟨![1, 0, 2, 3, 4], ![1, 0, 2, 3, 4], by decide, by decide⟩
                  (Or.inl rfl) adj03 rfl
                  (by simp only [hS0, hB]; decide) (by simp only [hS0, hB]; decide)
              have := hanon 1 0 2 3 (setWeight g 1 2 1) g 0 1 le_rfl one_pos le_rfl K1 K2
                (by rw [e3, e1]; exact h1)
              rw [e5] at this
              linarith
            · have K1 : KIso (fun _ : Fin 5 => ()) (support g) 1 2 (support (setWeight g 1 2 1)) 0
                  (support g) :=
                mk1 _ _ _ 2 0 ⟨![2, 1, 0, 4, 3], ![2, 1, 0, 4, 3], by decide, by decide⟩
                  adj12 (Or.inl rfl) rfl
                  (by simp only [hS1, hB]; decide) (by simp only [hS1, hB]; decide)
              have K2 : KIso (fun _ : Fin 5 => ()) (support g) 1 2
                  (support (setWeight (setWeight g 1 2 1) 2 1 0 )) 0
                  (support (setWeight g 0 3 0)) := by
                rw [e2]
                exact
                mk1 _ _ _ 2 0 ⟨![2, 4, 0, 3, 1], ![2, 4, 0, 3, 1], by decide, by decide⟩
                  (Or.inl rfl) adj03 rfl
                  (by simp only [hS0, hB]; decide) (by simp only [hS0, hB]; decide)
              have := hanon 2 0 1 3 (setWeight g 1 2 1) g 0 1 le_rfl one_pos le_rfl K1 K2
                (by rw [e4, e2]; exact h2)
              rw [e5] at this
              linarith

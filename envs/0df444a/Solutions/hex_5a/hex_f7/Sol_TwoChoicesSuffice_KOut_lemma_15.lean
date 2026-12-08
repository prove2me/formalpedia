-- Prove2me | solution 1 for TwoChoicesSuffice.KOut.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-08T19:47:25.238013+00:00
-- url     : https://prove2.me/submissions/e0ea2a33-8fa6-4491-92f0-956d8600cf7a

import Mathlib
import Definitions.hex_64.hex_d3.Def_TwoChoicesSuffice_KOut_Sampling
import Definitions.hex_4d.hex_63.Def_TwoChoicesSuffice_KOut_Potentials
import Definitions.hex_1b.hex_fb.Def_TwoChoicesSuffice_KOut_Leaders
import Definitions.hex_03.hex_c2.Def_TwoChoicesSuffice_KOut_Coloring
import Definitions.hex_f1.hex_2e.Def_TwoChoicesSuffice_KOut_Marked
import Theorems.hex_5f.hex_b9.Thm_TwoChoicesSuffice_KOut_lemma_16

open scoped Classical

namespace Lemma15Helpers

open TwoChoicesSuffice.KOut

section UnorderedHelpers

variable {V : Type*} [Fintype V]

lemma mem_choiceSet_of_adj_15 (G : SimpleGraph V) {v u : V} (h : G.Adj v u) :
    u ∈ choiceSet G v := by
  have hne : (Finset.univ.filter (G.Adj v)).Nonempty := ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, h⟩⟩
  simp [choiceSet, hne, h]

lemma adj_of_mem_choiceSet_ne_15 (G : SimpleGraph V) {v u : V}
    (hu : u ∈ choiceSet G v) (hne : u ≠ v) : G.Adj v u := by
  unfold choiceSet at hu
  split_ifs at hu with hne_set
  · exact (Finset.mem_filter.1 hu).2
  · simp at hu; exact absurd hu hne

lemma mem_outcomes_iff_15 (G : SimpleGraph V) (k : ℕ) (σ : V → Fin k → V) :
    σ ∈ outcomes G k ↔ ∀ v i, σ v i ∈ choiceSet G v := by
  simp [outcomes]

lemma mem_crossingEdges_iff_15 (G H : SimpleGraph V) (e : Sym2 V) :
    e ∈ crossingEdges G H ↔
      e ∈ G.edgeFinset ∧ ∀ u v : V, e = s(u, v) → ¬ H.Reachable u v := by
  simp [crossingEdges]

lemma mem_reserved_iff_15 (σ : V → Fin 2 → V) (S : Finset V) (v : V) :
    v ∈ reserved σ S ↔ v ∈ S ∧ σ v 1 ∉ S := by
  simp [reserved]

end UnorderedHelpers

section OrderedHelpers

variable {V : Type*} [Fintype V] [LinearOrder V]

lemma reachable_leader_15 (w : V → ℕ) (H : SimpleGraph V) (v : V) :
    H.Reachable v (leader w H v) := by
  let s := Finset.univ.filter fun u => H.Reachable v u
  have hs : s.Nonempty := ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, SimpleGraph.Reachable.refl v⟩⟩
  obtain ⟨a, ha, haeq⟩ := Finset.exists_mem_eq_sup' hs (rankKey w)
  have hrank : a = (ofLex (s.sup' hs (rankKey w))).2 := by
    have := congr_arg (fun x => (ofLex x).2) haeq
    simpa [rankKey] using this.symm
  unfold leader
  rw [← hrank]
  exact (Finset.mem_filter.1 ha).2

lemma leader_congr_15 (w : V → ℕ) (H : SimpleGraph V) {u v : V} (h : H.Reachable u v) :
    leader w H u = leader w H v := by
  unfold leader
  have hset : (Finset.univ.filter fun x => H.Reachable u x) =
      Finset.univ.filter fun x => H.Reachable v x := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩
  congr 1
  simp_rw [hset]

lemma rankKey_le_leader_15 (w : V → ℕ) (H : SimpleGraph V) {u v : V} (h : H.Reachable v u) :
    rankKey w u ≤ rankKey w (leader w H v) := by
  let s := Finset.univ.filter fun x => H.Reachable v x
  have hs : s.Nonempty := ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, SimpleGraph.Reachable.refl v⟩⟩
  have hu : u ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ u, h⟩
  have hle := Finset.le_sup' (rankKey w) hu
  have htop : rankKey w (ofLex (s.sup' hs (rankKey w))).2 = s.sup' hs (rankKey w) := by
    obtain ⟨a, _, haeq⟩ := Finset.exists_mem_eq_sup' hs (rankKey w)
    have hrank : a = (ofLex (s.sup' hs (rankKey w))).2 := by
      have := congr_arg (fun x => (ofLex x).2) haeq
      simpa [rankKey] using this.symm
    rw [← hrank]
    exact haeq.symm
  rw [leader, htop]
  exact hle

lemma leader_eq_of_le_15 (w : V → ℕ) {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂) {v : V}
    (hv : leader w H₂ v = v) : leader w H₁ v = v := by
  have hr1 : H₁.Reachable v (leader w H₁ v) := reachable_leader_15 w H₁ v
  have hr2 : H₂.Reachable v (leader w H₁ v) := hr1.mono hle
  have hk := rankKey_le_leader_15 w H₂ hr2
  rw [hv] at hk
  have hge : rankKey w v ≤ rankKey w (leader w H₁ v) :=
    rankKey_le_leader_15 w H₁ (SimpleGraph.Reachable.refl v)
  have heq := le_antisymm hk hge
  have := congr_arg (fun x => (ofLex x).2) heq
  simpa [rankKey] using this

lemma leader_idem_15 (w : V → ℕ) (H : SimpleGraph V) (v : V) :
    leader w H (leader w H v) = leader w H v :=
  (leader_congr_15 w H (reachable_leader_15 w H v)).symm

lemma depth_lt_card_15 (w : V → ℕ) (H : SimpleGraph V) (v : V) :
    depth w H v < Fintype.card V := by
  unfold depth
  obtain ⟨q⟩ := reachable_leader_15 w H v
  let p := q.toPath
  have hdist : H.dist v (leader w H v) ≤ p.1.length := H.dist_le p.1
  have hlen : p.1.support.length = p.1.length + 1 := SimpleGraph.Walk.length_support p.1
  have hcard : p.1.support.length ≤ Fintype.card V := p.2.support_nodup.length_le_card
  omega

lemma ownedCount_card_eq_zero (w : V → ℕ) (G H : SimpleGraph V) (P : V → V → Prop) :
    ownedCount w G H (Fintype.card V) P = 0 := by
  unfold ownedCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ ⟨u, v, _, _, hdepth, _⟩
  have := depth_lt_card_15 w H u
  omega

lemma markedExpect_nonneg (G : SimpleGraph V) (f : (V → Fin 2 → V) → Finset V → ℝ)
    (hf : ∀ σ S, 0 ≤ f σ S) : 0 ≤ markedExpect G f := by
  unfold markedExpect
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro σ _
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro c _
  exact hf σ (zeroSet c)

lemma markedExpect_le_of_le (G : SimpleGraph V) (f g : (V → Fin 2 → V) → Finset V → ℝ)
    (hfg : ∀ σ ∈ outcomes G 2, ∀ c ∈ properColorings 10 (prefixGraph G σ 1),
      f σ (zeroSet c) ≤ g σ (zeroSet c)) :
    markedExpect G f ≤ markedExpect G g := by
  unfold markedExpect
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro σ hσ
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro c hc
  exact hfg σ hσ c hc

lemma markedExpect_add (G : SimpleGraph V) (f g : (V → Fin 2 → V) → Finset V → ℝ) :
    markedExpect G (fun σ S => f σ S + g σ S) = markedExpect G f + markedExpect G g := by
  unfold markedExpect
  simp_rw [Finset.sum_add_distrib, add_div, Finset.sum_add_distrib]
  rw [add_div]

lemma markedExpect_const (G : SimpleGraph V) (a : ℝ) :
    markedExpect G (fun _ _ => a) = a := by
  unfold markedExpect
  have hne_out : (outcomes G 2).Nonempty := outcomes_nonempty G 2
  have hcard_out : ((outcomes G 2).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.Nonempty.card_pos hne_out).ne'
  have hinner : ∀ σ ∈ outcomes G 2,
      (∑ _c ∈ properColorings 10 (prefixGraph G σ 1), a) /
        (numColorings 10 (prefixGraph G σ 1) : ℝ) = a := by
    intro σ _
    have hne_col : (properColorings 10 (prefixGraph G σ 1)).Nonempty :=
      properColorings_prefixOne_nonempty G σ
    have hcard_col : (numColorings 10 (prefixGraph G σ 1) : ℝ) ≠ 0 := by
      unfold numColorings
      exact Nat.cast_ne_zero.2 (Finset.Nonempty.card_pos hne_col).ne'
    rw [Finset.sum_const, nsmul_eq_mul]
    change ((properColorings 10 (prefixGraph G σ 1)).card : ℝ) * a /
      ((properColorings 10 (prefixGraph G σ 1)).card : ℝ) = a
    have hcard_col' : ((properColorings 10 (prefixGraph G σ 1)).card : ℝ) ≠ 0 := hcard_col
    field_simp [hcard_col']
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard_out]

lemma markedDepth_zero_le_10n (G : SimpleGraph V) :
    markedExpect G (fun σ S => (markedDepth G σ S 0 : ℝ)) ≤ 10 * (Fintype.card V : ℝ) := by
  let ET := fun j => markedExpect G (fun σ S => (totalDepth G σ S j : ℝ))
  let EM := fun j => markedExpect G (fun σ S => (markedDepth G σ S j : ℝ))
  let EN := fun j => markedExpect G (fun σ S => (unmarkedDepth G σ S j : ℝ))
  let X := fun j => ET j + (1 / 2 : ℝ) * EM j
  have hET_eq : ∀ j, ET j = EM j + EN j := by
    intro j
    dsimp only [ET, EM, EN]
    rw [← markedExpect_add]
    congr 1; funext σ S
    simp [totalDepth]
  have hEM_nn : ∀ j, 0 ≤ EM j := fun j => markedExpect_nonneg G _ (fun _ _ => Nat.cast_nonneg _)
  have hEN_nn : ∀ j, 0 ≤ EN j := fun j => markedExpect_nonneg G _ (fun _ _ => Nat.cast_nonneg _)
  have hrec : ∀ j, X j ≤ (10 / 7 : ℝ) * (Fintype.card V : ℝ) + (6 / 7 : ℝ) * X (j + 1) := by
    intro j
    have h16 := lemma_16 G j
    have h1 : ET j ≤ (8 / 7 : ℝ) * (Fintype.card V : ℝ) + (8 / 7 : ℝ) * EM (j + 1) +
        (4 / 7 : ℝ) * EN (j + 1) := h16.1
    have h2 : EM j ≤ (4 / 7 : ℝ) * (Fintype.card V : ℝ) + (4 / 7 : ℝ) * EN (j + 1) := h16.2
    have hX1 : X (j + 1) = (3 / 2 : ℝ) * EM (j + 1) + EN (j + 1) := by
      dsimp only [X]
      rw [hET_eq (j + 1)]
      ring
    have hEM1 : 0 ≤ EM (j + 1) := hEM_nn (j + 1)
    dsimp only [X]
    rw [hET_eq (j + 1)]
    linarith
  have hX_card : X (Fintype.card V) = 0 := by
    have hm : EM (Fintype.card V) = 0 := by
      dsimp only [EM]
      have : (fun σ S => (markedDepth G σ S (Fintype.card V) : ℝ)) = fun _ _ => 0 := by
        funext σ S; simp [markedDepth, ownedCount_card_eq_zero]
      rw [this, markedExpect_const]
    have hn : EN (Fintype.card V) = 0 := by
      dsimp only [EN]
      have : (fun σ S => (unmarkedDepth G σ S (Fintype.card V) : ℝ)) = fun _ _ => 0 := by
        funext σ S; simp [unmarkedDepth, ownedCount_card_eq_zero]
      rw [this, markedExpect_const]
    dsimp only [X]
    rw [hET_eq (Fintype.card V), hm, hn]
    ring
  have hind : ∀ m j, j + m = Fintype.card V → X j ≤ 10 * (Fintype.card V : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro j hj
      have hj' : j = Fintype.card V := by omega
      rw [hj', hX_card]
      positivity
    | succ m ih =>
      intro j hj
      have hnext := ih (j + 1) (by omega)
      have hstep := hrec j
      linarith
  have hX0 := hind (Fintype.card V) 0 (by omega)
  have hEM0 : EM 0 ≤ X 0 := by
    dsimp only [X]
    rw [hET_eq 0]
    have := hEN_nn 0
    have := hEM_nn 0
    linarith
  exact hEM0.trans hX0

lemma augBase_le_cond (G : SimpleGraph V) (σ : V → Fin 2 → V) (S : Finset V) (v : V) :
    leader (relDeg G σ S) (augBase G σ S) v = v →
    leader (relDeg G σ S) (baseGraph G σ S) v = v ∧
      ¬ (G.Adj v (reservedChoice σ S v) ∧
        CompLower (relDeg G σ S) (baseGraph G σ S) v (reservedChoice σ S v)) := by
  intro hv_aug
  let w := relDeg G σ S
  let B := baseGraph G σ S
  let Bplus := augBase G σ S
  have hle : B ≤ Bplus := le_sup_left
  have hvB : leader w B v = v := leader_eq_of_le_15 w hle hv_aug
  refine ⟨hvB, ?_⟩
  rintro ⟨hadj, hcl⟩
  have hadj_aug : Bplus.Adj v (reservedChoice σ S v) := by
    right
    rw [SimpleGraph.fromEdgeSet_adj]
    refine ⟨⟨v, hvB, hadj, hcl, rfl⟩, G.ne_of_adj hadj⟩
  have hr_aug : Bplus.Reachable v (leader w B (reservedChoice σ S v)) :=
    (SimpleGraph.Adj.reachable hadj_aug).trans
      ((reachable_leader_15 w B (reservedChoice σ S v)).mono hle)
  have hle_rk := rankKey_le_leader_15 w Bplus hr_aug
  rw [hv_aug] at hle_rk
  unfold CompLower at hcl
  rw [hvB] at hcl
  exact not_lt_of_ge hle_rk hcl

lemma relPotential_le_sum_leaders (G : SimpleGraph V) (σ : V → Fin 2 → V) (S : Finset V) :
    relPotential G σ S (augBase G σ S) ≤
      ∑ v ∈ Finset.univ.filter (fun v => v ∈ reserved σ S ∧
          leader (relDeg G σ S) (baseGraph G σ S) v = v ∧
          ¬ (G.Adj v (σ v 1) ∧ CompLower (relDeg G σ S) (baseGraph G σ S) v (σ v 1))),
        relDeg G σ S v := by
  let w := relDeg G σ S
  let B := baseGraph G σ S
  let Bplus := augBase G σ S
  let L := Finset.univ.filter (fun v => v ∈ reserved σ S ∧ leader w B v = v ∧
    ¬ (G.Adj v (σ v 1) ∧ CompLower w B v (σ v 1)))
  have hcomp : ∀ C : Bplus.ConnectedComponent,
      (compVerts Bplus C).sup w ≤ w (leader w Bplus (Quot.out C)) := by
    intro C
    apply Finset.sup_le
    intro u hu
    have hreach : Bplus.Reachable (Quot.out C) u := by
      have h1 : Bplus.connectedComponentMk (Quot.out C) = C := Quot.out_eq C
      have h2 : Bplus.connectedComponentMk u = C := (Finset.mem_filter.1 hu).2
      exact SimpleGraph.ConnectedComponent.exact (h1.trans h2.symm)
    have hle := rankKey_le_leader_15 w Bplus hreach
    change (toLex (w u, u)) ≤ (toLex (w (leader w Bplus (Quot.out C)), _)) at hle
    exact (Prod.Lex.le_iff.1 hle).elim le_of_lt (fun h => le_of_eq h.1)
  have hsum1 : relPotential G σ S Bplus ≤
      ∑ C : Bplus.ConnectedComponent, w (leader w Bplus (Quot.out C)) := by
    unfold relPotential compPotential
    dsimp only [Bplus, w] at hcomp ⊢
    convert Finset.sum_le_sum (s := Finset.univ) (fun C _ => hcomp C) using 2
    · rfl
    · ext C; simp
  have hinj : ∀ C₁ C₂ : Bplus.ConnectedComponent,
      leader w Bplus (Quot.out C₁) = leader w Bplus (Quot.out C₂) → C₁ = C₂ := by
    intro C₁ C₂ heq
    have h1 : Bplus.Reachable (Quot.out C₁) (leader w Bplus (Quot.out C₁)) :=
      reachable_leader_15 w Bplus _
    have h2 : Bplus.Reachable (Quot.out C₂) (leader w Bplus (Quot.out C₂)) :=
      reachable_leader_15 w Bplus _
    have h12 : Bplus.Reachable (Quot.out C₁) (Quot.out C₂) := h1.trans (heq ▸ h2.symm)
    rw [← Quot.out_eq C₁, ← Quot.out_eq C₂]
    exact SimpleGraph.ConnectedComponent.eq.2 h12
  have hsum2 : ∑ C : Bplus.ConnectedComponent, w (leader w Bplus (Quot.out C)) =
      ∑ C ∈ Finset.univ.filter (fun C : Bplus.ConnectedComponent =>
        leader w Bplus (Quot.out C) ∈ reserved σ S), w (leader w Bplus (Quot.out C)) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro C _ hnot
    rw [Finset.mem_filter] at hnot
    have hnotR : leader w Bplus (Quot.out C) ∉ reserved σ S := fun h => hnot ⟨Finset.mem_univ C, h⟩
    simp [w, relDeg, hnotR]
  let fC : Bplus.ConnectedComponent → V := fun C => leader w Bplus (Quot.out C)
  have hsub_img : (Finset.univ.filter (fun C : Bplus.ConnectedComponent =>
      fC C ∈ reserved σ S)).image fC ⊆ L := by
    intro v hv
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hv
    have hR : fC C ∈ reserved σ S := (Finset.mem_filter.1 hC).2
    have hL : leader w Bplus (fC C) = fC C := leader_idem_15 w Bplus (Quot.out C)
    have haug := augBase_le_cond G σ S _ hL
    have hrc : reservedChoice σ S (fC C) = σ (fC C) 1 := by simp [reservedChoice, hR]
    rw [hrc] at haug
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hR, haug.1, haug.2⟩
  calc relPotential G σ S Bplus
      ≤ ∑ C ∈ Finset.univ.filter (fun C : Bplus.ConnectedComponent =>
          fC C ∈ reserved σ S), w (fC C) := by
        rw [← hsum2]; exact hsum1
    _ = ∑ v ∈ (Finset.univ.filter (fun C : Bplus.ConnectedComponent =>
          fC C ∈ reserved σ S)).image fC, w v := by
        symm
        apply Finset.sum_image
        intro C₁ _ C₂ _ heq
        exact hinj C₁ C₂ heq
    _ ≤ ∑ v ∈ L, w v := Finset.sum_le_sum_of_subset hsub_img

lemma prefixOne_update_one (G : SimpleGraph V) (σ : V → Fin 2 → V) (v u : V) :
    prefixGraph G (Function.update σ v (Function.update (σ v) 1 u)) 1 = prefixGraph G σ 1 := by
  ext a b
  simp only [prefixGraph, choiceGraph]
  constructor
  · rintro ⟨hadj, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
    · refine ⟨hadj, Or.inl ⟨i, hi, ?_⟩⟩
      have hi0 : i = 0 := by ext; omega
      subst hi0
      by_cases hav : a = v
      · subst hav; rw [Function.update_self] at heq; simpa using heq
      · rw [Function.update_of_ne hav] at heq; exact heq
    · refine ⟨hadj, Or.inr ⟨i, hi, ?_⟩⟩
      have hi0 : i = 0 := by ext; omega
      subst hi0
      by_cases hbv : b = v
      · subst hbv; rw [Function.update_self] at heq; simpa using heq
      · rw [Function.update_of_ne hbv] at heq; exact heq
  · rintro ⟨hadj, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
    · refine ⟨hadj, Or.inl ⟨i, hi, ?_⟩⟩
      have hi0 : i = 0 := by ext; omega
      subst hi0
      by_cases hav : a = v
      · subst hav; rw [Function.update_self]; simpa using heq
      · rw [Function.update_of_ne hav]; exact heq
    · refine ⟨hadj, Or.inr ⟨i, hi, ?_⟩⟩
      have hi0 : i = 0 := by ext; omega
      subst hi0
      by_cases hbv : b = v
      · subst hbv; rw [Function.update_self]; simpa using heq
      · rw [Function.update_of_ne hbv]; exact heq

lemma reserved_update_one (σ : V → Fin 2 → V) (S : Finset V) (v u : V)
    (hvS : v ∈ S) (huS : u ∉ S) (hvR : v ∈ reserved σ S) :
    reserved (Function.update σ v (Function.update (σ v) 1 u)) S = reserved σ S := by
  ext x
  rw [mem_reserved_iff_15, mem_reserved_iff_15]
  constructor
  · rintro ⟨hxS, hx1⟩
    refine ⟨hxS, ?_⟩
    by_cases hxv : x = v
    · subst hxv; exact (mem_reserved_iff_15 σ S x).1 hvR |>.2
    · rwa [Function.update_of_ne hxv] at hx1
  · rintro ⟨hxS, hx1⟩
    refine ⟨hxS, ?_⟩
    by_cases hxv : x = v
    · subst hxv; rw [Function.update_self, Function.update_self]; exact huS
    · rw [Function.update_of_ne hxv]; exact hx1

lemma relDeg_update_one (G : SimpleGraph V) (σ : V → Fin 2 → V) (S : Finset V) (v u : V)
    (hvS : v ∈ S) (huS : u ∉ S) (hvR : v ∈ reserved σ S) :
    relDeg G (Function.update σ v (Function.update (σ v) 1 u)) S = relDeg G σ S := by
  funext x
  unfold relDeg
  rw [reserved_update_one σ S v u hvS huS hvR]

lemma baseGraph_update_one (G : SimpleGraph V) (σ : V → Fin 2 → V) (S : Finset V) (v u : V)
    (hvS : v ∈ S) :
    baseGraph G (Function.update σ v (Function.update (σ v) 1 u)) S = baseGraph G σ S := by
  ext a b
  simp only [baseGraph, choiceGraph]
  constructor
  · rintro ⟨hadj, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
    · refine ⟨hadj, Or.inl ⟨i, hi, ?_⟩⟩
      by_cases hav : a = v
      · subst hav
        have hi0 : i = 0 := by
          rcases hi with h0 | ⟨_, haS⟩
          · ext; exact h0
          · exact absurd hvS haS
        subst hi0
        rw [Function.update_self] at heq; simpa using heq
      · rw [Function.update_of_ne hav] at heq; exact heq
    · refine ⟨hadj, Or.inr ⟨i, hi, ?_⟩⟩
      by_cases hbv : b = v
      · subst hbv
        have hi0 : i = 0 := by
          rcases hi with h0 | ⟨_, hbS⟩
          · ext; exact h0
          · exact absurd hvS hbS
        subst hi0
        rw [Function.update_self] at heq; simpa using heq
      · rw [Function.update_of_ne hbv] at heq; exact heq
  · rintro ⟨hadj, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
    · refine ⟨hadj, Or.inl ⟨i, hi, ?_⟩⟩
      by_cases hav : a = v
      · subst hav
        have hi0 : i = 0 := by
          rcases hi with h0 | ⟨_, haS⟩
          · ext; exact h0
          · exact absurd hvS haS
        subst hi0
        rw [Function.update_self]; simpa using heq
      · rw [Function.update_of_ne hav]; exact heq
    · refine ⟨hadj, Or.inr ⟨i, hi, ?_⟩⟩
      by_cases hbv : b = v
      · subst hbv
        have hi0 : i = 0 := by
          rcases hi with h0 | ⟨_, hbS⟩
          · ext; exact h0
          · exact absurd hvS hbS
        subst hi0
        rw [Function.update_self]; simpa using heq
      · rw [Function.update_of_ne hbv]; exact heq

lemma switch_sum_eq (G : SimpleGraph V) (v : V) :
    ∑ σ ∈ outcomes G 2,
      (∑ c ∈ properColorings 10 (prefixGraph G σ 1),
        if v ∈ reserved σ (zeroSet c) ∧
            leader (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) v = v ∧
            ¬ (G.Adj v (σ v 1) ∧
              CompLower (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) v (σ v 1))
        then (relDeg G σ (zeroSet c) v : ℝ) else 0) /
      (numColorings 10 (prefixGraph G σ 1) : ℝ) =
    ∑ σ ∈ outcomes G 2,
      (∑ c ∈ properColorings 10 (prefixGraph G σ 1),
        if v ∈ reserved σ (zeroSet c) ∧
            leader (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) v = v
        then (((Finset.univ.filter fun u => G.Adj v u ∧ u ∉ zeroSet c ∧
            (CompLower (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) u v ∨
              (baseGraph G σ (zeroSet c)).Reachable v u)).card : ℕ) : ℝ) else 0) /
      (numColorings 10 (prefixGraph G σ 1) : ℝ) := by
  let Uset (c : V → Fin 10) : Finset V :=
    Finset.univ.filter fun u => G.Adj v u ∧ u ∉ zeroSet c
  let Wset (σ : V → Fin 2 → V) (c : V → Fin 10) : Finset V :=
    Finset.univ.filter fun u => G.Adj v u ∧ u ∉ zeroSet c ∧
      (CompLower (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) u v ∨
        (baseGraph G σ (zeroSet c)).Reachable v u)
  let LHS := ((outcomes G 2).sigma fun σ =>
    ((properColorings 10 (prefixGraph G σ 1)).filter fun c =>
      v ∈ reserved σ (zeroSet c) ∧
      leader (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) v = v ∧
      ¬ (G.Adj v (σ v 1) ∧
        CompLower (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) v (σ v 1))).sigma
      fun c => Uset c)
  let RHS := ((outcomes G 2).sigma fun σ =>
    ((properColorings 10 (prefixGraph G σ 1)).filter fun c =>
      v ∈ reserved σ (zeroSet c) ∧
      leader (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) v = v).sigma
      fun c => Wset σ c)
  have hLHS : ∑ σ ∈ outcomes G 2,
      (∑ c ∈ properColorings 10 (prefixGraph G σ 1),
        if v ∈ reserved σ (zeroSet c) ∧
            leader (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) v = v ∧
            ¬ (G.Adj v (σ v 1) ∧
              CompLower (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) v (σ v 1))
        then (relDeg G σ (zeroSet c) v : ℝ) else 0) /
      (numColorings 10 (prefixGraph G σ 1) : ℝ) =
      ∑ x ∈ LHS, (1 : ℝ) / (numColorings 10 (prefixGraph G x.1 1) : ℝ) := by
    dsimp only [LHS]
    rw [Finset.sum_sigma]
    simp_rw [Finset.sum_sigma]
    simp only [Finset.sum_const, nsmul_eq_mul]
    simp_rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro σ _
    simp_rw [apply_ite (fun x => x / (numColorings 10 (prefixGraph G σ 1) : ℝ)), zero_div]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c hc
    have hc' := Finset.mem_filter.1 hc
    have hvR : v ∈ reserved σ (zeroSet c) := hc'.2.1
    have hdeg : (Uset c).card = relDeg G σ (zeroSet c) v := by
      simp only [Uset, relDeg, hvR, if_true]
      convert rfl
    rw [hdeg, ← mul_one_div]
  have hRHS : ∑ σ ∈ outcomes G 2,
      (∑ c ∈ properColorings 10 (prefixGraph G σ 1),
        if v ∈ reserved σ (zeroSet c) ∧
            leader (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) v = v
        then (((Wset σ c).card : ℕ) : ℝ) else 0) /
      (numColorings 10 (prefixGraph G σ 1) : ℝ) =
      ∑ x ∈ RHS, (1 : ℝ) / (numColorings 10 (prefixGraph G x.1 1) : ℝ) := by
    dsimp only [RHS]
    rw [Finset.sum_sigma]
    simp_rw [Finset.sum_sigma]
    simp only [Finset.sum_const, nsmul_eq_mul]
    simp_rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro σ _
    simp_rw [apply_ite (fun x => x / (numColorings 10 (prefixGraph G σ 1) : ℝ)), zero_div]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    rw [← mul_one_div]
  rw [hLHS, hRHS]
  refine Finset.sum_bij (fun x _ =>
    ⟨Function.update x.1 v (Function.update (x.1 v) 1 x.2.2), ⟨x.2.1, x.1 v 1⟩⟩) ?_ ?_ ?_ ?_
  · rintro ⟨σ, c, u⟩ hx
    rw [Finset.mem_sigma] at hx
    rcases hx with ⟨hσ, hcu⟩
    rw [Finset.mem_sigma, Finset.mem_filter] at hcu
    rcases hcu with ⟨⟨hc, hvR, hL, hnot⟩, hu_mem⟩
    have hu_f := Finset.mem_filter.1 hu_mem
    have hadj_u : G.Adj v u := hu_f.2.1
    have huS : u ∉ zeroSet c := hu_f.2.2
    have hvS : v ∈ zeroSet c := (mem_reserved_iff_15 σ (zeroSet c) v).1 hvR |>.1
    let σ' := Function.update σ v (Function.update (σ v) 1 u)
    have hσ' : σ' ∈ outcomes G 2 := by
      rw [mem_outcomes_iff_15] at hσ ⊢
      intro a i
      by_cases hav : a = v
      · subst hav; dsimp only [σ']; rw [Function.update_self]
        by_cases hi1 : i = 1
        · subst hi1; rw [Function.update_self]; exact mem_choiceSet_of_adj_15 G hadj_u
        · rw [Function.update_of_ne hi1]; exact hσ a i
      · dsimp only [σ']; rw [Function.update_of_ne hav]; exact hσ a i
    have hpref : prefixGraph G σ' 1 = prefixGraph G σ 1 := prefixOne_update_one G σ v u
    have hres : reserved σ' (zeroSet c) = reserved σ (zeroSet c) :=
      reserved_update_one σ (zeroSet c) v u hvS huS hvR
    have hrel : relDeg G σ' (zeroSet c) = relDeg G σ (zeroSet c) :=
      relDeg_update_one G σ (zeroSet c) v u hvS huS hvR
    have hbase : baseGraph G σ' (zeroSet c) = baseGraph G σ (zeroSet c) :=
      baseGraph_update_one G σ (zeroSet c) v u hvS
    have h1_notS : σ v 1 ∉ zeroSet c := (mem_reserved_iff_15 σ (zeroSet c) v).1 hvR |>.2
    have h1_ne : σ v 1 ≠ v := fun h => h1_notS (by rw [h]; exact hvS)
    have hadj_1 : G.Adj v (σ v 1) :=
      adj_of_mem_choiceSet_ne_15 G ((mem_outcomes_iff_15 G 2 σ).1 hσ v 1) h1_ne
    have h1_cond : CompLower (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) (σ v 1) v ∨
        (baseGraph G σ (zeroSet c)).Reachable v (σ v 1) := by
      have hnot_cl : ¬ CompLower (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) v (σ v 1) :=
        fun h => hnot ⟨hadj_1, h⟩
      rcases lt_trichotomy
          (rankKey (relDeg G σ (zeroSet c)) (leader (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) (σ v 1)))
          (rankKey (relDeg G σ (zeroSet c)) (leader (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) v)) with
        hlt | heq | hgt
      · exact Or.inl hlt
      · right
        have hleq : leader (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) (σ v 1) =
            leader (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) v := by
          have := congr_arg (fun x => (ofLex x).2) heq
          simpa [rankKey] using this
        have r1 := reachable_leader_15 (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) v
        have r2 := reachable_leader_15 (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) (σ v 1)
        exact r1.trans (hleq ▸ r2.symm)
      · exact absurd hgt hnot_cl
    rw [Finset.mem_sigma]
    refine ⟨hσ', Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨?_, ?_, ?_⟩, ?_⟩⟩
    · rwa [hpref]
    · rwa [hres]
    · rwa [hrel, hbase]
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj_1, h1_notS, ?_⟩
      rwa [hrel, hbase]
  · rintro ⟨σ₁, c₁, u₁⟩ _ ⟨σ₂, c₂, u₂⟩ _ heq
    have h2_eq : (⟨c₁, σ₁ v 1⟩ : (_ : V → Fin 10) × V) = ⟨c₂, σ₂ v 1⟩ := eq_of_heq (Sigma.mk.inj heq).2
    have hc_eq : c₁ = c₂ := (Sigma.mk.inj h2_eq).1
    have hw_eq : σ₁ v 1 = σ₂ v 1 := eq_of_heq (Sigma.mk.inj h2_eq).2
    have hσ_upd : Function.update σ₁ v (Function.update (σ₁ v) 1 u₁) =
        Function.update σ₂ v (Function.update (σ₂ v) 1 u₂) := (Sigma.mk.inj heq).1
    have hu_eq : u₁ = u₂ := by
      have := congr_fun (congr_fun hσ_upd v) 1
      simpa [Function.update_self] using this
    have hσ_eq : σ₁ = σ₂ := by
      funext a i
      by_cases hav : a = v
      · subst hav
        by_cases hi1 : i = 1
        · subst hi1; exact hw_eq
        · have := congr_fun (congr_fun hσ_upd a) i
          simpa [Function.update_self, Function.update_of_ne hi1] using this
      · have := congr_fun (congr_fun hσ_upd a) i
        simpa [Function.update_of_ne hav] using this
    subst hc_eq hu_eq hσ_eq
    rfl
  · rintro ⟨σ', c, w'⟩ hy
    rw [Finset.mem_sigma] at hy
    rcases hy with ⟨hσ', hcw'⟩
    rw [Finset.mem_sigma, Finset.mem_filter] at hcw'
    rcases hcw' with ⟨⟨hc, hvR', hL'⟩, hw'_mem⟩
    have hw'_f := Finset.mem_filter.1 hw'_mem
    have hadj_w' : G.Adj v w' := hw'_f.2.1
    have hwS' : w' ∉ zeroSet c := hw'_f.2.2.1
    have hw_cond : CompLower (relDeg G σ' (zeroSet c)) (baseGraph G σ' (zeroSet c)) w' v ∨
        (baseGraph G σ' (zeroSet c)).Reachable v w' := hw'_f.2.2.2
    have hvS : v ∈ zeroSet c := (mem_reserved_iff_15 σ' (zeroSet c) v).1 hvR' |>.1
    let σ := Function.update σ' v (Function.update (σ' v) 1 w')
    have hσ : σ ∈ outcomes G 2 := by
      rw [mem_outcomes_iff_15] at hσ' ⊢
      intro a i
      by_cases hav : a = v
      · subst hav; dsimp only [σ]; rw [Function.update_self]
        by_cases hi1 : i = 1
        · subst hi1; rw [Function.update_self]; exact mem_choiceSet_of_adj_15 G hadj_w'
        · rw [Function.update_of_ne hi1]; exact hσ' a i
      · dsimp only [σ]; rw [Function.update_of_ne hav]; exact hσ' a i
    have hpref : prefixGraph G σ 1 = prefixGraph G σ' 1 := prefixOne_update_one G σ' v w'
    have hres : reserved σ (zeroSet c) = reserved σ' (zeroSet c) :=
      reserved_update_one σ' (zeroSet c) v w' hvS hwS' hvR'
    have hrel : relDeg G σ (zeroSet c) = relDeg G σ' (zeroSet c) :=
      relDeg_update_one G σ' (zeroSet c) v w' hvS hwS' hvR'
    have hbase : baseGraph G σ (zeroSet c) = baseGraph G σ' (zeroSet c) :=
      baseGraph_update_one G σ' (zeroSet c) v w' hvS
    have h1_notS : σ' v 1 ∉ zeroSet c := (mem_reserved_iff_15 σ' (zeroSet c) v).1 hvR' |>.2
    have h1_ne : σ' v 1 ≠ v := fun h => h1_notS (by rw [h]; exact hvS)
    have hadj_1 : G.Adj v (σ' v 1) :=
      adj_of_mem_choiceSet_ne_15 G ((mem_outcomes_iff_15 G 2 σ').1 hσ' v 1) h1_ne
    have hnot : ¬ (G.Adj v (σ v 1) ∧
        CompLower (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) v (σ v 1)) := by
      rintro ⟨_, hcl⟩
      have hσ1 : σ v 1 = w' := by dsimp only [σ]; rw [Function.update_self, Function.update_self]
      rw [hσ1, hrel, hbase] at hcl
      rcases hw_cond with hcl2 | hreach
      · exact lt_asymm hcl hcl2
      · unfold CompLower at hcl
        rw [leader_congr_15 (relDeg G σ' (zeroSet c)) (baseGraph G σ' (zeroSet c)) hreach] at hcl
        exact lt_irrefl _ hcl
    refine ⟨⟨σ, c, σ' v 1⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      refine ⟨hσ, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨?_, ?_, ?_, hnot⟩, ?_⟩⟩
      · rwa [hpref]
      · rwa [hres]
      · rwa [hrel, hbase]
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj_1, h1_notS⟩
    · have hupd : Function.update σ v (Function.update (σ v) 1 (σ' v 1)) = σ' := by
        funext a i
        by_cases hav : a = v
        · subst hav; dsimp only [σ]; rw [Function.update_self]
          by_cases hi1 : i = 1
          · subst hi1; simp
          · simp [Function.update_of_ne hi1]
        · dsimp only [σ]; simp [hav]
      have hw'_eq : σ v 1 = w' := by dsimp only [σ]; rw [Function.update_self, Function.update_self]
      exact Sigma.ext hupd (heq_of_eq (Sigma.ext rfl (heq_of_eq hw'_eq)))
  · rintro ⟨σ, c, u⟩ _
    dsimp only
    rw [prefixOne_update_one]

lemma sum_lower_le_markedDepth (G : SimpleGraph V) (σ : V → Fin 2 → V) (S : Finset V) :
    ∑ v ∈ Finset.univ.filter (fun v => v ∈ reserved σ S ∧
        leader (relDeg G σ S) (baseGraph G σ S) v = v),
      (Finset.univ.filter fun u => G.Adj v u ∧ u ∉ S ∧
        CompLower (relDeg G σ S) (baseGraph G σ S) u v).card ≤
      markedDepth G σ S 0 := by
  let w := relDeg G σ S
  let B := baseGraph G σ S
  let P := (Finset.univ.filter fun v => v ∈ reserved σ S ∧ leader w B v = v).sigma
    fun v => Finset.univ.filter fun u => G.Adj v u ∧ u ∉ S ∧ CompLower w B u v
  let Q := (crossingEdges G B).filter fun e =>
    ∃ u v : V, e = s(u, v) ∧ CompLower w B v u ∧ depth w B u = 0 ∧ Allowed S u v ∧ u ∈ S
  have hP : ∑ v ∈ Finset.univ.filter (fun v => v ∈ reserved σ S ∧ leader w B v = v),
      (Finset.univ.filter fun u => G.Adj v u ∧ u ∉ S ∧ CompLower w B u v).card = P.card := by
    rw [Finset.card_sigma]
  rw [hP]
  unfold markedDepth ownedCount
  refine Finset.card_le_card_of_injOn (fun x => s(x.1, x.2)) ?_ ?_
  · rintro ⟨v, u⟩ hx
    rw [Finset.mem_coe, Finset.mem_sigma] at hx
    rcases hx with ⟨hv, hu⟩
    have hvR : v ∈ reserved σ S := (Finset.mem_filter.1 hv).2.1
    have hvS : v ∈ S := (mem_reserved_iff_15 σ S v).1 hvR |>.1
    have hvL : leader w B v = v := (Finset.mem_filter.1 hv).2.2
    have hadj : G.Adj v u := (Finset.mem_filter.1 hu).2.1
    have huS : u ∉ S := (Finset.mem_filter.1 hu).2.2.1
    have hcl : CompLower w B u v := (Finset.mem_filter.1 hu).2.2.2
    have hsep : ¬ B.Reachable v u := by
      intro hr
      unfold CompLower at hcl
      rw [leader_congr_15 w B hr] at hcl
      exact lt_irrefl _ hcl
    have hcross : s(v, u) ∈ crossingEdges G B := by
      rw [mem_crossingEdges_iff_15]
      refine ⟨SimpleGraph.mem_edgeFinset.2 hadj, fun a b heq => ?_⟩
      rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsep
      · exact fun h => hsep h.symm
    have hdepth : depth w B v = 0 := by simp [depth, hvL]
    have hallow : Allowed S v u := fun h => huS h.2
    simp only [Finset.mem_coe, Finset.mem_filter]
    exact ⟨hcross, v, u, rfl, hcl, hdepth, hallow, hvS⟩
  · rintro ⟨v₁, u₁⟩ hx₁ ⟨v₂, u₂⟩ hx₂ heq
    rw [Finset.mem_coe, Finset.mem_sigma] at hx₁ hx₂
    have hcl₁ : CompLower w B u₁ v₁ := (Finset.mem_filter.1 hx₁.2).2.2.2
    have hcl₂ : CompLower w B u₂ v₂ := (Finset.mem_filter.1 hx₂.2).2.2.2
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (hcl₁.trans hcl₂) (lt_irrefl _)

lemma sum_same_le_card (G : SimpleGraph V) (σ : V → Fin 2 → V) (S : Finset V) :
    ∑ v ∈ Finset.univ.filter (fun v => v ∈ reserved σ S ∧
        leader (relDeg G σ S) (baseGraph G σ S) v = v),
      (Finset.univ.filter fun u => G.Adj v u ∧ u ∉ S ∧ (baseGraph G σ S).Reachable v u).card ≤
      Fintype.card V := by
  let w := relDeg G σ S
  let B := baseGraph G σ S
  let P := (Finset.univ.filter fun v => v ∈ reserved σ S ∧ leader w B v = v).sigma
    fun v => Finset.univ.filter fun u => G.Adj v u ∧ u ∉ S ∧ B.Reachable v u
  have hP : ∑ v ∈ Finset.univ.filter (fun v => v ∈ reserved σ S ∧ leader w B v = v),
      (Finset.univ.filter fun u => G.Adj v u ∧ u ∉ S ∧ B.Reachable v u).card = P.card := by
    rw [Finset.card_sigma]
  rw [hP]
  have hle : P.card ≤ (Finset.univ : Finset V).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.2) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    rintro ⟨v₁, u₁⟩ hx₁ ⟨v₂, u₂⟩ hx₂ heq
    dsimp only at heq
    subst heq
    rw [Finset.mem_coe, Finset.mem_sigma] at hx₁ hx₂
    have hv₁ : leader w B v₁ = v₁ := (Finset.mem_filter.1 hx₁.1).2.2
    have hv₂ : leader w B v₂ = v₂ := (Finset.mem_filter.1 hx₂.1).2.2
    have hr₁ : B.Reachable v₁ u₁ := (Finset.mem_filter.1 hx₁.2).2.2.2
    have hr₂ : B.Reachable v₂ u₁ := (Finset.mem_filter.1 hx₂.2).2.2.2
    have hv_eq : v₁ = v₂ := by
      calc v₁ = leader w B v₁ := hv₁.symm
        _ = leader w B u₁ := leader_congr_15 w B hr₁
        _ = leader w B v₂ := leader_congr_15 w B hr₂.symm
        _ = v₂ := hv₂
    subst hv_eq
    rfl
  simpa using hle

end OrderedHelpers

end Lemma15Helpers

open TwoChoicesSuffice.KOut in
theorem solution {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    markedExpect G (fun σ S => (relPotential G σ S (augBase G σ S) : ℝ)) ≤
      11 * (Fintype.card V : ℝ) := by
  have hM0 := Lemma15Helpers.markedDepth_zero_le_10n G
  have hrel : markedExpect G (fun σ S => (relPotential G σ S (augBase G σ S) : ℝ)) ≤
      markedExpect G (fun σ S => (markedDepth G σ S 0 : ℝ)) + (Fintype.card V : ℝ) := by
    have h1 : markedExpect G (fun σ S => (relPotential G σ S (augBase G σ S) : ℝ)) ≤
        markedExpect G (fun σ S => ∑ v : V,
          if v ∈ reserved σ S ∧ leader (relDeg G σ S) (baseGraph G σ S) v = v ∧
              ¬ (G.Adj v (σ v 1) ∧ CompLower (relDeg G σ S) (baseGraph G σ S) v (σ v 1))
          then (relDeg G σ S v : ℝ) else 0) := by
      apply Lemma15Helpers.markedExpect_le_of_le
      intro σ _ c _
      have h := Lemma15Helpers.relPotential_le_sum_leaders G σ (zeroSet c)
      have h' : (relPotential G σ (zeroSet c) (augBase G σ (zeroSet c)) : ℝ) ≤
          ∑ v ∈ Finset.univ.filter (fun v => v ∈ reserved σ (zeroSet c) ∧
              leader (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) v = v ∧
              ¬ (G.Adj v (σ v 1) ∧
                CompLower (relDeg G σ (zeroSet c)) (baseGraph G σ (zeroSet c)) v (σ v 1))),
            (relDeg G σ (zeroSet c) v : ℝ) := by
        exact_mod_cast h
      rwa [Finset.sum_filter] at h'
    have h2 : markedExpect G (fun σ S => ∑ v : V,
          if v ∈ reserved σ S ∧ leader (relDeg G σ S) (baseGraph G σ S) v = v ∧
              ¬ (G.Adj v (σ v 1) ∧ CompLower (relDeg G σ S) (baseGraph G σ S) v (σ v 1))
          then (relDeg G σ S v : ℝ) else 0) =
        markedExpect G (fun σ S => ∑ v : V,
          if v ∈ reserved σ S ∧ leader (relDeg G σ S) (baseGraph G σ S) v = v
          then (((Finset.univ.filter fun u => G.Adj v u ∧ u ∉ S ∧
              (CompLower (relDeg G σ S) (baseGraph G σ S) u v ∨
                (baseGraph G σ S).Reachable v u)).card : ℕ) : ℝ) else 0) := by
      unfold markedExpect
      congr 1
      have hswap : ∀ (f : (V → Fin 2 → V) → (V → Fin 10) → V → ℝ),
          (∑ σ ∈ outcomes G 2, (∑ c ∈ properColorings 10 (prefixGraph G σ 1), ∑ v : V, f σ c v) /
            (numColorings 10 (prefixGraph G σ 1) : ℝ)) =
          ∑ v : V, ∑ σ ∈ outcomes G 2, (∑ c ∈ properColorings 10 (prefixGraph G σ 1), f σ c v) /
            (numColorings 10 (prefixGraph G σ 1) : ℝ) := by
        intro f
        simp_rw [Finset.sum_comm (s := properColorings 10 _) (t := Finset.univ), Finset.sum_div]
        exact Finset.sum_comm
      rw [hswap, hswap]
      apply Finset.sum_congr rfl
      intro v _
      exact Lemma15Helpers.switch_sum_eq G v
    have h3 : markedExpect G (fun σ S => ∑ v : V,
          if v ∈ reserved σ S ∧ leader (relDeg G σ S) (baseGraph G σ S) v = v
          then (((Finset.univ.filter fun u => G.Adj v u ∧ u ∉ S ∧
              (CompLower (relDeg G σ S) (baseGraph G σ S) u v ∨
                (baseGraph G σ S).Reachable v u)).card : ℕ) : ℝ) else 0) ≤
        markedExpect G (fun σ S => (markedDepth G σ S 0 : ℝ) + (Fintype.card V : ℝ)) := by
      apply Lemma15Helpers.markedExpect_le_of_le
      intro σ _ c _
      let S := zeroSet c
      have hcard_split : ∀ v : V,
          (Finset.univ.filter fun u => G.Adj v u ∧ u ∉ S ∧
              (CompLower (relDeg G σ S) (baseGraph G σ S) u v ∨
                (baseGraph G σ S).Reachable v u)).card ≤
          (Finset.univ.filter fun u => G.Adj v u ∧ u ∉ S ∧
              CompLower (relDeg G σ S) (baseGraph G σ S) u v).card +
          (Finset.univ.filter fun u => G.Adj v u ∧ u ∉ S ∧
              (baseGraph G σ S).Reachable v u).card := by
        intro v
        have hsub : (Finset.univ.filter fun u => G.Adj v u ∧ u ∉ S ∧
              (CompLower (relDeg G σ S) (baseGraph G σ S) u v ∨
                (baseGraph G σ S).Reachable v u)) ⊆
            (Finset.univ.filter fun u => G.Adj v u ∧ u ∉ S ∧
              CompLower (relDeg G σ S) (baseGraph G σ S) u v) ∪
            (Finset.univ.filter fun u => G.Adj v u ∧ u ∉ S ∧
              (baseGraph G σ S).Reachable v u) := by
          intro u hu
          rw [Finset.mem_union]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          rcases hu.2.2 with h1 | h2
          · exact Or.inl ⟨hu.1, hu.2.1, h1⟩
          · exact Or.inr ⟨hu.1, hu.2.1, h2⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hsum_nat : (∑ v : V, if v ∈ reserved σ S ∧ leader (relDeg G σ S) (baseGraph G σ S) v = v
          then (Finset.univ.filter fun u => G.Adj v u ∧ u ∉ S ∧
              (CompLower (relDeg G σ S) (baseGraph G σ S) u v ∨
                (baseGraph G σ S).Reachable v u)).card else 0) ≤
          markedDepth G σ S 0 + Fintype.card V := by
        have hstep1 : (∑ v : V, if v ∈ reserved σ S ∧ leader (relDeg G σ S) (baseGraph G σ S) v = v
            then (Finset.univ.filter fun u => G.Adj v u ∧ u ∉ S ∧
                (CompLower (relDeg G σ S) (baseGraph G σ S) u v ∨
                  (baseGraph G σ S).Reachable v u)).card else 0) ≤
            (∑ v : V, ((if v ∈ reserved σ S ∧ leader (relDeg G σ S) (baseGraph G σ S) v = v
              then (Finset.univ.filter fun u => G.Adj v u ∧ u ∉ S ∧
                CompLower (relDeg G σ S) (baseGraph G σ S) u v).card else 0) +
              (if v ∈ reserved σ S ∧ leader (relDeg G σ S) (baseGraph G σ S) v = v
              then (Finset.univ.filter fun u => G.Adj v u ∧ u ∉ S ∧
                (baseGraph G σ S).Reachable v u).card else 0))) := by
          apply Finset.sum_le_sum
          intro v _
          by_cases hv : v ∈ reserved σ S ∧ leader (relDeg G σ S) (baseGraph G σ S) v = v
          · simp only [hv, if_true]; exact hcard_split v
          · simp only [hv, if_false, add_zero, le_refl]
        have hstep2 : (∑ v : V, ((if v ∈ reserved σ S ∧ leader (relDeg G σ S) (baseGraph G σ S) v = v
              then (Finset.univ.filter fun u => G.Adj v u ∧ u ∉ S ∧
                CompLower (relDeg G σ S) (baseGraph G σ S) u v).card else 0) +
              (if v ∈ reserved σ S ∧ leader (relDeg G σ S) (baseGraph G σ S) v = v
              then (Finset.univ.filter fun u => G.Adj v u ∧ u ∉ S ∧
                (baseGraph G σ S).Reachable v u).card else 0))) =
            (∑ v ∈ Finset.univ.filter (fun v => v ∈ reserved σ S ∧
                leader (relDeg G σ S) (baseGraph G σ S) v = v),
              (Finset.univ.filter fun u => G.Adj v u ∧ u ∉ S ∧
                CompLower (relDeg G σ S) (baseGraph G σ S) u v).card) +
            (∑ v ∈ Finset.univ.filter (fun v => v ∈ reserved σ S ∧
                leader (relDeg G σ S) (baseGraph G σ S) v = v),
              (Finset.univ.filter fun u => G.Adj v u ∧ u ∉ S ∧
                (baseGraph G σ S).Reachable v u).card) := by
          rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
        exact hstep1.trans (hstep2 ▸ Nat.add_le_add (Lemma15Helpers.sum_lower_le_markedDepth G σ S)
          (Lemma15Helpers.sum_same_le_card G σ S))
      exact_mod_cast hsum_nat
    rw [Lemma15Helpers.markedExpect_add, Lemma15Helpers.markedExpect_const] at h3
    linarith
  linarith

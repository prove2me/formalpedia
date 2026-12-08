-- Prove2me | solution 1 for TwoChoicesSuffice.KOut.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-08T14:47:28.228166+00:00
-- url     : https://prove2.me/submissions/4026d667-4342-4f90-8674-4eb19ff8f392

import Mathlib
import Definitions.hex_64.hex_d3.Def_TwoChoicesSuffice_KOut_Sampling
import Definitions.hex_4d.hex_63.Def_TwoChoicesSuffice_KOut_Potentials
import Definitions.hex_1b.hex_fb.Def_TwoChoicesSuffice_KOut_Leaders
import Theorems.hex_b9.hex_11.Thm_TwoChoicesSuffice_KOut_lemma_9

open scoped Classical

namespace TwoChoicesSuffice.KOut

private lemma reachable_leader_6 {V : Type*} [Fintype V] [LinearOrder V]
    (w : V → ℕ) (H : SimpleGraph V) (v : V) :
    H.Reachable v (leader w H v) := by
  unfold leader
  set s := Finset.univ.filter fun u => H.Reachable v u
  have hs : s.Nonempty := ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, SimpleGraph.Reachable.refl v⟩⟩
  obtain ⟨a, ha, haeq⟩ := Finset.exists_mem_eq_sup' hs (rankKey w)
  have hrank : a = (ofLex (s.sup' hs (rankKey w))).2 := by
    have := congr_arg (fun x => (ofLex x).2) haeq
    simpa [rankKey] using this.symm
  rw [← hrank]
  exact (Finset.mem_filter.1 ha).2

private lemma leader_congr_of_reachable_6 {V : Type*} [Fintype V] [LinearOrder V]
    (w : V → ℕ) (H : SimpleGraph V) {u v : V} (h : H.Reachable u v) :
    leader w H u = leader w H v := by
  unfold leader
  have hset : (Finset.univ.filter fun x => H.Reachable u x) =
      (Finset.univ.filter fun x => H.Reachable v x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hux => h.symm.trans hux, fun hvx => h.trans hvx⟩
  simp_rw [hset]

private lemma rankKey_le_leader {V : Type*} [Fintype V] [LinearOrder V]
    (w : V → ℕ) (H : SimpleGraph V) {u v : V} (h : H.Reachable v u) :
    rankKey w u ≤ rankKey w (leader w H v) := by
  unfold leader
  set s := Finset.univ.filter fun x => H.Reachable v x
  have hs : s.Nonempty := ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, SimpleGraph.Reachable.refl v⟩⟩
  have hu : u ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ u, h⟩
  have hle := Finset.le_sup' (rankKey w) hu
  have htop : rankKey w (ofLex (s.sup' hs (rankKey w))).2 = s.sup' hs (rankKey w) := by
    obtain ⟨a, _, haeq⟩ := Finset.exists_mem_eq_sup' hs (rankKey w)
    rw [haeq]
    rfl
  rwa [htop]

private lemma leader_idempotent {V : Type*} [Fintype V] [LinearOrder V]
    (w : V → ℕ) (H : SimpleGraph V) (v : V) :
    leader w H (leader w H v) = leader w H v :=
  (leader_congr_of_reachable_6 w H (reachable_leader_6 w H v)).symm

private lemma compPotential_eq_sum_leaders {V : Type*} [Fintype V] [LinearOrder V]
    (w : V → ℕ) (J : SimpleGraph V) :
    compPotential w J = ∑ v ∈ Finset.univ.filter (fun v => leader w J v = v), w v := by
  unfold compPotential
  rw [Subsingleton.elim
    (@SimpleGraph.instFintypeConnectedComponent V J (fun a b => Classical.propDecidable (a = b))
      inferInstance (fun a b => Classical.propDecidable (J.Adj a b)))
    inferInstance]
  refine Finset.sum_bij (fun (C : J.ConnectedComponent) _ => leader w J (Quot.out C)) ?_ ?_ ?_ ?_
  · intro C _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact leader_idempotent w J (Quot.out C)
  · intro C₁ _ C₂ _ heq
    have hr₁ : J.connectedComponentMk (Quot.out C₁) = C₁ := Quot.out_eq C₁
    have hr₂ : J.connectedComponentMk (Quot.out C₂) = C₂ := Quot.out_eq C₂
    have h1 : J.Reachable (Quot.out C₁) (leader w J (Quot.out C₁)) :=
      reachable_leader_6 w J (Quot.out C₁)
    have h2 : J.Reachable (Quot.out C₂) (leader w J (Quot.out C₂)) :=
      reachable_leader_6 w J (Quot.out C₂)
    have h12 : J.Reachable (Quot.out C₁) (Quot.out C₂) := h1.trans (heq ▸ h2.symm)
    rw [← hr₁, ← hr₂]
    exact SimpleGraph.ConnectedComponent.eq.2 h12
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨J.connectedComponentMk v, Finset.mem_univ _, ?_⟩
    have hmk : J.Reachable (Quot.out (J.connectedComponentMk v)) v :=
      SimpleGraph.ConnectedComponent.eq.1 (Quot.out_eq (J.connectedComponentMk v))
    rw [leader_congr_of_reachable_6 w J hmk, hv]
  · intro C _
    have hmem : leader w J (Quot.out C) ∈ compVerts J C := by
      simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      have hout : J.connectedComponentMk (Quot.out C) = C := Quot.out_eq C
      conv_rhs => rw [← hout]
      exact SimpleGraph.ConnectedComponent.eq.2 (reachable_leader_6 w J (Quot.out C)).symm
    apply le_antisymm
    · refine Finset.sup_le fun u hu => ?_
      simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hr : J.Reachable (Quot.out C) u := by
        have hout : J.connectedComponentMk (Quot.out C) = C := Quot.out_eq C
        rw [← hout] at hu
        exact SimpleGraph.ConnectedComponent.eq.1 hu.symm
      have hle := rankKey_le_leader w J hr
      exact (Prod.Lex.le_iff.1 hle).elim le_of_lt (fun h => le_of_eq h.1)
    · exact Finset.le_sup hmem

private lemma degPotential_augment_le {V : Type*} [Fintype V] [LinearOrder V]
    (G H : SimpleGraph V) (t : V → V) :
    degPotential G (augment (fun v => G.degree v) G H t) ≤
      ∑ v ∈ Finset.univ.filter (fun v => leader (fun x => G.degree x) H v = v),
        if G.Adj v (t v) ∧ CompLower (fun x => G.degree x) H v (t v) then 0 else G.degree v := by
  set w : V → ℕ := fun x => G.degree x
  set J := augment w G H t
  have hHJ : H ≤ J := le_sup_left
  unfold degPotential
  rw [compPotential_eq_sum_leaders w J]
  have hsub : Finset.univ.filter (fun v => leader w J v = v) ⊆
      Finset.univ.filter (fun v => leader w H v = v) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    have h1 : rankKey w v ≤ rankKey w (leader w H v) :=
      rankKey_le_leader w H (SimpleGraph.Reachable.refl v)
    have h2 : rankKey w (leader w H v) ≤ rankKey w (leader w J v) :=
      rankKey_le_leader w J ((reachable_leader_6 w H v).mono hHJ)
    rw [hv] at h2
    have heq : rankKey w (leader w H v) = rankKey w v := le_antisymm h2 h1
    exact congr_arg (fun x => (ofLex x).2) heq
  calc ∑ v ∈ Finset.univ.filter (fun v => leader w J v = v), w v
      ≤ ∑ v ∈ Finset.univ.filter (fun v => leader w J v = v),
          if G.Adj v (t v) ∧ CompLower w H v (t v) then 0 else w v := by
        refine Finset.sum_le_sum fun v hv => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        split_ifs with hcond
        · exfalso
          have hadjJ : J.Adj v (t v) := by
            right
            rw [SimpleGraph.fromEdgeSet_adj]
            refine ⟨⟨v, (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩))).2,
              hcond.1, hcond.2, rfl⟩, ?_⟩
            exact G.ne_of_adj hcond.1
          have hreachJ : J.Reachable v (leader w H (t v)) :=
            (SimpleGraph.Adj.reachable hadjJ).trans ((reachable_leader_6 w H (t v)).mono hHJ)
          have hle := rankKey_le_leader w J hreachJ
          rw [hv] at hle
          have hlt : rankKey w v < rankKey w (leader w H (t v)) := by
            have hvL := (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩))).2
            have hcl := hcond.2
            unfold CompLower at hcl
            rwa [hvL] at hcl
          exact not_lt_of_ge hle hlt
        · exact le_rfl
    _ ≤ ∑ v ∈ Finset.univ.filter (fun v => leader w H v = v),
          if G.Adj v (t v) ∧ CompLower w H v (t v) then 0 else w v :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

private lemma sum_leader_bad_neighbors {V : Type*} [Fintype V] [LinearOrder V]
    (G H : SimpleGraph V) :
    ∑ v ∈ Finset.univ.filter (fun v => leader (fun x => G.degree x) H v = v),
        (Finset.univ.filter fun x =>
          G.Adj v x ∧ ¬ CompLower (fun y => G.degree y) H v x).card ≤
      Fintype.card V + leaderLowerNeighbors G H := by
  set w : V → ℕ := fun x => G.degree x
  set L := Finset.univ.filter (fun v => leader w H v = v)
  have hsplit : ∀ v ∈ L,
      (Finset.univ.filter fun x => G.Adj v x ∧ ¬ CompLower w H v x).card ≤
        (Finset.univ.filter fun x => H.Reachable v x).card +
          (Finset.univ.filter fun x => G.Adj v x ∧ CompLower w H x v).card := by
    intro v hv
    have hvL : leader w H v = v := (Finset.mem_filter.1 hv).2
    calc (Finset.univ.filter fun x => G.Adj v x ∧ ¬ CompLower w H v x).card
        ≤ ((Finset.univ.filter fun x => H.Reachable v x) ∪
            (Finset.univ.filter fun x => G.Adj v x ∧ CompLower w H x v)).card := by
          refine Finset.card_le_card fun x hx => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
          rcases hx with ⟨hadj, hncl⟩
          unfold CompLower at hncl ⊢
          rw [hvL] at hncl ⊢
          rcases lt_trichotomy (rankKey w (leader w H x)) (rankKey w v) with hlt | heq | hgt
          · exact Or.inr ⟨hadj, hlt⟩
          · left
            have hle : leader w H x = v := congr_arg (fun y => (ofLex y).2) heq
            have hrx : H.Reachable x v := hle ▸ reachable_leader_6 w H x
            exact hrx.symm
          · exact absurd hgt hncl
      _ ≤ _ := Finset.card_union_le _ _
  calc ∑ v ∈ L, (Finset.univ.filter fun x => G.Adj v x ∧ ¬ CompLower w H v x).card
      ≤ ∑ v ∈ L, ((Finset.univ.filter fun x => H.Reachable v x).card +
          (Finset.univ.filter fun x => G.Adj v x ∧ CompLower w H x v).card) :=
        Finset.sum_le_sum hsplit
    _ = (∑ v ∈ L, (Finset.univ.filter fun x => H.Reachable v x).card) +
          leaderLowerNeighbors G H := by
        rw [Finset.sum_add_distrib]; rfl
    _ ≤ Fintype.card V + leaderLowerNeighbors G H := by
        gcongr
        have hdisj : Set.PairwiseDisjoint (L : Set V)
            (fun v => Finset.univ.filter fun x => H.Reachable v x) := by
          intro v₁ hv₁ v₂ hv₂ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          simp only [L, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂ hx₁ hx₂
          have hr : H.Reachable v₁ v₂ := hx₁.trans hx₂.symm
          have heq := leader_congr_of_reachable_6 w H hr
          rw [hv₁, hv₂] at heq
          exact hne heq
        rw [← Finset.card_biUnion hdisj]
        exact Finset.card_le_univ _

private lemma sum_thirdSet_eval {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (v : V) (f : V → ℝ) :
    (∑ t ∈ Fintype.piFinset (fun u => choiceSet G u), f (t v)) /
        ((Fintype.piFinset (fun u => choiceSet G u)).card : ℝ) =
      (∑ x ∈ choiceSet G v, f x) / ((choiceSet G v).card : ℝ) := by
  set thirdSet := Fintype.piFinset (fun u => choiceSet G u)
  have hfiber : ∀ x ∈ choiceSet G v, ∀ y ∈ choiceSet G v,
      (thirdSet.filter fun t => t v = x).card = (thirdSet.filter fun t => t v = y).card := by
    intro x hx y hy
    refine Finset.card_bij (fun t _ => Function.update t v y) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, thirdSet, Fintype.mem_piFinset] at ht ⊢
      refine ⟨fun u => ?_, by simp⟩
      by_cases huv : u = v
      · subst huv; simpa using hy
      · simpa [Function.update_of_ne huv] using ht.1 u
    · intro t₁ ht₁ t₂ ht₂ h
      simp only [Finset.mem_filter] at ht₁ ht₂
      funext u
      by_cases huv : u = v
      · subst huv; rw [ht₁.2, ht₂.2]
      · have := congr_fun h u
        simpa [Function.update_of_ne huv] using this
    · intro t' ht'
      simp only [Finset.mem_filter, thirdSet, Fintype.mem_piFinset] at ht'
      refine ⟨Function.update t' v x, ?_, ?_⟩
      · simp only [Finset.mem_filter, thirdSet, Fintype.mem_piFinset]
        refine ⟨fun u => ?_, by simp⟩
        by_cases huv : u = v
        · subst huv; simp [hx]
        · simpa [Function.update_of_ne huv] using ht'.1 u
      · funext u
        by_cases huv : u = v
        · subst huv; simp [ht'.2]
        · simp [Function.update_of_ne huv]
  obtain ⟨x₀, hx₀⟩ := choiceSet_nonempty G v
  set F := (thirdSet.filter fun t => t v = x₀).card
  have hcard_eq : thirdSet.card = (choiceSet G v).card * F := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun t => t v) (s := thirdSet)
      (t := choiceSet G v) (fun t ht => (Fintype.mem_piFinset.1 ht) v)
    rw [hsum]
    have hconst : ∀ x ∈ choiceSet G v, (thirdSet.filter fun t => t v = x).card = F :=
      fun x hx => hfiber x hx x₀ hx₀
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_eq : ∑ t ∈ thirdSet, f (t v) = (F : ℝ) * ∑ x ∈ choiceSet G v, f x := by
    have h1 : ∑ t ∈ thirdSet, f (t v) =
        ∑ x ∈ choiceSet G v, ∑ t ∈ thirdSet.filter (fun t => t v = x), f (t v) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := thirdSet) (t := choiceSet G v)
        (g := fun t => t v) (fun t ht => (Fintype.mem_piFinset.1 ht) v) (f := fun t => f (t v))]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hcon : ∑ t ∈ thirdSet.filter (fun t => t v = x), f (t v) =
        ∑ _t ∈ thirdSet.filter (fun t => t v = x), f x :=
      Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2]
    rw [hcon, Finset.sum_const, nsmul_eq_mul, hfiber x hx x₀ hx₀, mul_comm]
  have hF_pos : (F : ℝ) ≠ 0 := by
    have hthird_ne : thirdSet.Nonempty :=
      Fintype.piFinset_nonempty.2 fun u => choiceSet_nonempty G u
    have hcard_pos : 0 < thirdSet.card := hthird_ne.card_pos
    rw [hcard_eq] at hcard_pos
    exact Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_left hcard_pos).ne'
  rw [hsum_eq, hcard_eq]
  push_cast
  rw [mul_comm ((choiceSet G v).card : ℝ) (F : ℝ), mul_div_mul_left _ _ hF_pos]

private lemma cond_expect_augTwoOut_le {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (σ₂ : V → Fin 2 → V) :
    (∑ t ∈ Fintype.piFinset (fun u => choiceSet G u),
        (degPotential G (augment (fun v => G.degree v) G (prefixGraph G σ₂ 2) t) : ℝ)) /
        ((Fintype.piFinset (fun u => choiceSet G u)).card : ℝ) ≤
      (Fintype.card V : ℝ) + (leaderLowerNeighbors G (prefixGraph G σ₂ 2) : ℝ) := by
  set thirdSet := Fintype.piFinset (fun u => choiceSet G u)
  set H := prefixGraph G σ₂ 2
  set w : V → ℕ := fun v => G.degree v
  set L := Finset.univ.filter (fun v => leader w H v = v)
  have hthird_pos : (0 : ℝ) < (thirdSet.card : ℝ) := by
    exact_mod_cast (Fintype.piFinset_nonempty.2 fun u => choiceSet_nonempty G u).card_pos
  calc (∑ t ∈ thirdSet, (degPotential G (augment w G H t) : ℝ)) / (thirdSet.card : ℝ)
      ≤ (∑ t ∈ thirdSet, ∑ v ∈ L,
          if G.Adj v (t v) ∧ CompLower w H v (t v) then (0 : ℝ) else (G.degree v : ℝ)) /
            (thirdSet.card : ℝ) := by
        gcongr with t _
        exact_mod_cast degPotential_augment_le G H t
    _ = ∑ v ∈ L, (∑ t ∈ thirdSet,
          if G.Adj v (t v) ∧ CompLower w H v (t v) then (0 : ℝ) else (G.degree v : ℝ)) /
            (thirdSet.card : ℝ) := by
        rw [Finset.sum_comm, Finset.sum_div]
    _ = ∑ v ∈ L, (∑ x ∈ choiceSet G v,
          if G.Adj v x ∧ CompLower w H v x then (0 : ℝ) else (G.degree v : ℝ)) /
            ((choiceSet G v).card : ℝ) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        exact sum_thirdSet_eval G v (fun x =>
          if G.Adj v x ∧ CompLower w H v x then (0 : ℝ) else (G.degree v : ℝ))
    _ ≤ ∑ v ∈ L, ((Finset.univ.filter fun x => G.Adj v x ∧ ¬ CompLower w H v x).card : ℝ) := by
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases hdeg : G.degree v = 0
        · simp [hdeg]
        · have hne : (Finset.univ.filter (G.Adj v)).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro he
            have : G.degree v = 0 := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              have hsub : G.neighborFinset v = Finset.univ.filter (G.Adj v) := by
                ext x; simp [SimpleGraph.mem_neighborFinset]
              rw [hsub, he, Finset.card_empty]
            exact hdeg this
          have hcs : choiceSet G v = Finset.univ.filter (G.Adj v) := by
            unfold choiceSet; rw [if_pos hne]
          have hcard_cs : (choiceSet G v).card = G.degree v := by
            rw [hcs, ← SimpleGraph.card_neighborFinset_eq_degree]
            congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]
          rw [hcard_cs]
          have hdeg_pos : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hdeg)
          rw [div_le_iff₀ hdeg_pos]
          have hsum_f : ∑ x ∈ choiceSet G v,
              (if G.Adj v x ∧ CompLower w H v x then (0 : ℝ) else (G.degree v : ℝ)) =
              ((Finset.univ.filter fun x => G.Adj v x ∧ ¬ CompLower w H v x).card : ℝ) *
                (G.degree v : ℝ) := by
            rw [hcs]
            have hite : ∀ x ∈ Finset.univ.filter (G.Adj v),
                (if G.Adj v x ∧ CompLower w H v x then (0 : ℝ) else (G.degree v : ℝ)) =
                (if ¬ CompLower w H v x then (G.degree v : ℝ) else 0) := by
              intro x hx
              have hadj := (Finset.mem_filter.1 hx).2
              by_cases hc : CompLower w H v x <;> simp [hadj, hc]
            rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
            simp only [Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
          rw [hsum_f]
    _ ≤ (Fintype.card V : ℝ) + (leaderLowerNeighbors G H : ℝ) := by
        exact_mod_cast sum_leader_bad_neighbors G H

end TwoChoicesSuffice.KOut

open TwoChoicesSuffice.KOut in
theorem solution {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    kOutExpect G 3 (fun σ => (degPotential G (augTwoOut G σ) : ℝ)) ≤
      2 * (Fintype.card V : ℝ) := by
  let thirdSet := Fintype.piFinset (fun u => choiceSet G u)
  have hthird_ne : thirdSet.Nonempty :=
    Fintype.piFinset_nonempty.2 fun u => choiceSet_nonempty G u
  let split : (V → Fin 3 → V) → (V → Fin 2 → V) × (V → V) :=
    fun σ => (fun v i => σ v ⟨i.val, by omega⟩, fun v => σ v 2)
  let merge : (V → Fin 2 → V) × (V → V) → (V → Fin 3 → V) :=
    fun p v i => if hi : i.val < 2 then p.1 v ⟨i.val, hi⟩ else p.2 v
  have h_mem : ∀ σ ∈ outcomes G 3, split σ ∈ outcomes G 2 ×ˢ thirdSet := by
    intro σ hσ
    simp only [outcomes, thirdSet, Finset.mem_product, Fintype.mem_piFinset] at hσ ⊢
    exact ⟨fun v i => hσ v ⟨i.val, by omega⟩, fun v => hσ v 2⟩
  have h_inj : ∀ σ₁ ∈ outcomes G 3, ∀ σ₂ ∈ outcomes G 3, split σ₁ = split σ₂ → σ₁ = σ₂ := by
    intro σ₁ _ σ₂ _ h
    ext v i
    fin_cases i
    · exact congr_fun (congr_fun (congr_arg Prod.fst h) v) 0
    · exact congr_fun (congr_fun (congr_arg Prod.fst h) v) 1
    · exact congr_fun (congr_arg Prod.snd h) v
  have h_surj : ∀ p ∈ outcomes G 2 ×ˢ thirdSet, ∃ σ, ∃ (_ : σ ∈ outcomes G 3), split σ = p := by
    rintro ⟨σ₂, t⟩ hp
    simp only [outcomes, thirdSet, Finset.mem_product, Fintype.mem_piFinset] at hp
    refine ⟨merge (σ₂, t), ?_, ?_⟩
    · simp only [outcomes, Fintype.mem_piFinset]
      intro v i
      fin_cases i
      · simp [merge, hp.1 v 0]
      · simp [merge, hp.1 v 1]
      · simp [merge, hp.2 v]
    · ext v i
      · fin_cases i <;> simp [split, merge]
      · simp [split, merge]
  have haug : ∀ σ : V → Fin 3 → V,
      augTwoOut G σ = augment (fun v => G.degree v) G (prefixGraph G (split σ).1 2) (split σ).2 := by
    intro σ
    unfold augTwoOut
    have hp : prefixGraph G σ 2 = prefixGraph G (split σ).1 2 := by
      ext u w
      simp only [prefixGraph, choiceGraph]
      constructor
      · rintro ⟨hadj, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
        · exact ⟨hadj, Or.inl ⟨⟨i.val, hi⟩, hi, heq⟩⟩
        · exact ⟨hadj, Or.inr ⟨⟨i.val, hi⟩, hi, heq⟩⟩
      · rintro ⟨hadj, ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩⟩
        · exact ⟨hadj, Or.inl ⟨⟨i.val, by omega⟩, hi, heq⟩⟩
        · exact ⟨hadj, Or.inr ⟨⟨i.val, by omega⟩, hi, heq⟩⟩
    have ht : thirdChoice σ = (split σ).2 := by
      ext v; simp [thirdChoice, split]
    rw [hp, ht]
  have hsum : ∑ σ ∈ outcomes G 3, (degPotential G (augTwoOut G σ) : ℝ) =
      ∑ p ∈ outcomes G 2 ×ˢ thirdSet,
        (degPotential G (augment (fun v => G.degree v) G (prefixGraph G p.1 2) p.2) : ℝ) := by
    refine Finset.sum_bij (fun σ _ => split σ) h_mem h_inj h_surj ?_
    intro σ _
    rw [haug σ]
  have hcard : ((outcomes G 3).card : ℝ) =
      ((outcomes G 2).card : ℝ) * (thirdSet.card : ℝ) := by
    have hc := Finset.card_bij (fun σ _ => split σ) h_mem h_inj h_surj
    rw [hc, Finset.card_product]
    push_cast
    rfl
  unfold kOutExpect
  rw [hsum, Finset.sum_product, hcard]
  have hdiv : (∑ σ₂ ∈ outcomes G 2, ∑ t ∈ thirdSet,
        (degPotential G (augment (fun v => G.degree v) G (prefixGraph G σ₂ 2) t) : ℝ)) /
        (((outcomes G 2).card : ℝ) * (thirdSet.card : ℝ)) =
      (∑ σ₂ ∈ outcomes G 2,
        (∑ t ∈ thirdSet,
          (degPotential G (augment (fun v => G.degree v) G (prefixGraph G σ₂ 2) t) : ℝ)) /
            (thirdSet.card : ℝ)) / ((outcomes G 2).card : ℝ) := by
    rw [Finset.sum_div]
    simp_rw [mul_comm ((outcomes G 2).card : ℝ) (thirdSet.card : ℝ), ← div_div]
    rw [← Finset.sum_div]
  rw [hdiv]
  have h9 := TwoChoicesSuffice.KOut.lemma_9 G
  unfold kOutExpect at h9
  have havg : (∑ σ₂ ∈ outcomes G 2,
        (∑ t ∈ thirdSet,
          (degPotential G (augment (fun v => G.degree v) G (prefixGraph G σ₂ 2) t) : ℝ)) /
            (thirdSet.card : ℝ)) / ((outcomes G 2).card : ℝ) ≤
      (∑ σ₂ ∈ outcomes G 2,
        ((Fintype.card V : ℝ) + (leaderLowerNeighbors G (prefixGraph G σ₂ 2) : ℝ))) /
          ((outcomes G 2).card : ℝ) := by
    gcongr with σ₂ _
    exact cond_expect_augTwoOut_le G σ₂
  have hconst : (∑ σ₂ ∈ outcomes G 2,
        ((Fintype.card V : ℝ) + (leaderLowerNeighbors G (prefixGraph G σ₂ 2) : ℝ))) /
          ((outcomes G 2).card : ℝ) =
      (Fintype.card V : ℝ) +
        (∑ σ₂ ∈ outcomes G 2, (leaderLowerNeighbors G (prefixGraph G σ₂ 2) : ℝ)) /
          ((outcomes G 2).card : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_div]
    have hne : ((outcomes G 2).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (outcomes_nonempty G 2).card_pos.ne'
    rw [mul_div_cancel_left₀ _ hne]
  linarith

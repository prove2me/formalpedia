-- Prove2me | solution 1 for TwoChoicesSuffice.KOut.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-08T14:15:06.796897+00:00
-- url     : https://prove2.me/submissions/ebac7dfb-6283-4817-9c5b-dd62f4175f1f

import Mathlib
import Definitions.hex_64.hex_d3.Def_TwoChoicesSuffice_KOut_Sampling
import Definitions.hex_1b.hex_fb.Def_TwoChoicesSuffice_KOut_Leaders
import Theorems.hex_82.hex_93.Thm_TwoChoicesSuffice_KOut_lemma_8

open scoped Classical

namespace TwoChoicesSuffice.KOut

private lemma reachable_leader {V : Type*} [Fintype V] [LinearOrder V]
    (w : V → ℕ) (H : SimpleGraph V) (v : V) :
    H.Reachable v (leader w H v) := by
  unfold leader
  set s := Finset.univ.filter fun u => H.Reachable v u
  have hs : s.Nonempty := ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, SimpleGraph.Reachable.refl v⟩⟩
  have hmem : (s.sup' hs (rankKey w)) ∈ (s.image (rankKey w)) := by
    obtain ⟨a, ha, haeq⟩ := Finset.exists_mem_eq_sup' hs (rankKey w)
    exact haeq ▸ Finset.mem_image_of_mem _ ha
  obtain ⟨a, ha, haeq⟩ := Finset.mem_image.1 hmem
  have hrank : a = (ofLex (s.sup' hs (rankKey w))).2 := by
    have := congr_arg (fun x => (ofLex x).2) haeq
    simpa [rankKey] using this
  rw [← hrank]
  exact (Finset.mem_filter.1 ha).2

private lemma leader_congr_of_reachable {V : Type*} [Fintype V] [LinearOrder V]
    (w : V → ℕ) (H : SimpleGraph V) {u v : V} (h : H.Reachable u v) :
    leader w H u = leader w H v := by
  unfold leader
  have hset : (Finset.univ.filter fun x => H.Reachable u x) =
      (Finset.univ.filter fun x => H.Reachable v x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hux => h.symm.trans hux, fun hvx => h.trans hvx⟩
  simp_rw [hset]

private lemma not_reachable_of_compLower {V : Type*} [Fintype V] [LinearOrder V]
    {w : V → ℕ} {H : SimpleGraph V} {x v : V} (h : CompLower w H x v) :
    ¬ H.Reachable x v := by
  intro hr
  unfold CompLower at h
  rw [leader_congr_of_reachable w H hr] at h
  exact lt_irrefl _ h

private lemma compLower_asymm {V : Type*} [Fintype V] [LinearOrder V]
    {w : V → ℕ} {H : SimpleGraph V} {x v : V} (h : CompLower w H x v) :
    ¬ CompLower w H v x := by
  unfold CompLower at h ⊢
  exact lt_asymm h

private lemma depth_eq_zero_iff {V : Type*} [Fintype V] [LinearOrder V]
    (w : V → ℕ) (H : SimpleGraph V) (u : V) :
    depth w H u = 0 ↔ leader w H u = u := by
  unfold depth
  have hr := reachable_leader w H u
  rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable]
  constructor
  · rintro (h | h)
    · exact h.symm
    · exact absurd hr h
  · intro h
    exact Or.inl h.symm

private lemma depth_lt_card {V : Type*} [Fintype V] [LinearOrder V]
    (w : V → ℕ) (H : SimpleGraph V) (u : V) :
    depth w H u < Fintype.card V := by
  unfold depth
  obtain ⟨p⟩ := reachable_leader w H u
  let q := p.bypass
  have hlen : H.dist u (leader w H u) ≤ q.length := SimpleGraph.dist_le q
  have hnodup : q.support.Nodup := (p.bypass_isPath).support_nodup
  have hcard := hnodup.length_le_card
  have hqlen : q.length + 1 = q.support.length := (SimpleGraph.Walk.length_support q).symm
  omega

private lemma depthCrossing_card_eq_zero {V : Type*} [Fintype V] [LinearOrder V]
    (G H : SimpleGraph V) :
    depthCrossing G H (Fintype.card V) = 0 := by
  simp only [depthCrossing, ownedCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro e _ ⟨u, v, _, _, hdepth, _⟩
  exact absurd hdepth (Nat.ne_of_lt (depth_lt_card _ H u))

private lemma leaderLowerNeighbors_eq_depthCrossing_zero {V : Type*} [Fintype V] [LinearOrder V]
    (G H : SimpleGraph V) :
    leaderLowerNeighbors G H = depthCrossing G H 0 := by
  unfold leaderLowerNeighbors depthCrossing ownedCount
  set w : V → ℕ := fun x => G.degree x
  let S₁ : Finset (Σ _ : V, V) :=
    (Finset.univ.filter (fun v => leader w H v = v)).sigma
      (fun v => Finset.univ.filter fun x => G.Adj v x ∧ CompLower w H x v)
  have hS₁ : ∑ v ∈ Finset.univ.filter (fun v => leader w H v = v),
      (Finset.univ.filter fun x => G.Adj v x ∧ CompLower w H x v).card = S₁.card := by
    rw [Finset.card_sigma]
  rw [hS₁]
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨v, x⟩ hp
    simp only [S₁, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hv, hadj, hcl⟩
    simp only [Finset.mem_filter, crossingEdges, SimpleGraph.mem_edgeFinset]
    refine ⟨⟨hadj, ?_⟩, v, x, rfl, hcl, (depth_eq_zero_iff w H v).2 hv, trivial⟩
    intro a b hab
    rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun hr => not_reachable_of_compLower hcl hr.symm
    · exact not_reachable_of_compLower hcl
  · rintro ⟨v₁, x₁⟩ hp₁ ⟨v₂, x₂⟩ hp₂ heq
    simp only [S₁, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, hcl₁⟩
    rcases hp₂ with ⟨_, _, hcl₂⟩
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hcl₂ (compLower_asymm hcl₁)
  · intro e he
    simp only [Finset.mem_filter, crossingEdges, SimpleGraph.mem_edgeFinset] at he
    rcases he with ⟨⟨hadj, _⟩, u, v, rfl, hcl, hdepth, _⟩
    refine ⟨⟨u, v⟩, ?_, rfl⟩
    simp only [S₁, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(depth_eq_zero_iff w H u).1 hdepth, hadj, hcl⟩

end TwoChoicesSuffice.KOut

open TwoChoicesSuffice.KOut in
theorem solution {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    kOutExpect G 2 (fun σ => (leaderLowerNeighbors G (prefixGraph G σ 2) : ℝ)) ≤
      (Fintype.card V : ℝ) := by
  have hbound : ∀ m ≤ Fintype.card V,
      kOutExpect G 2 (fun σ => (depthCrossing G (prefixGraph G σ 2) (Fintype.card V - m) : ℝ)) ≤
        (Fintype.card V : ℝ) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.sub_zero, depthCrossing_card_eq_zero, Nat.cast_zero, kOutExpect,
        Finset.sum_const_zero, zero_div]
      exact Nat.cast_nonneg _
    | succ m ih =>
      have hm' : m ≤ Fintype.card V := by omega
      have hih := ih hm'
      have hrec := TwoChoicesSuffice.KOut.lemma_8 G (Fintype.card V - (m + 1))
      have hsub : Fintype.card V - (m + 1) + 1 = Fintype.card V - m := by omega
      rw [hsub] at hrec
      linarith
  have h0 := hbound (Fintype.card V) le_rfl
  rw [Nat.sub_self] at h0
  simpa [leaderLowerNeighbors_eq_depthCrossing_zero] using h0

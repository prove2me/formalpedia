-- Prove2me | solution 1 for IntervalMaxCutEPTAS.Scheme.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:57:05.82104+00:00
-- url     : https://prove2.me/submissions/d87d2f62-37c2-47b9-a5e3-9ef3d801e4b6

import Mathlib
import Definitions.hex_ac.hex_ec.Def_IntervalMaxCutEPTAS_Scheme_Rank

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.MA

open IntervalMaxCutEPTAS.Scheme

variable {n : ℕ}

def owner : Fin n ⊕ Fin n → Fin n := Sum.elim id id

theorem card_filter_sum' (p : Fin n ⊕ Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = (Finset.univ.filter (fun u => p (Sum.inl u))).card +
      (Finset.univ.filter (fun u => p (Sum.inr u))).card := by
  simp only [Finset.card_filter, Fintype.sum_sum_type]

theorem rank_surj (ρ : RankRep n) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n) :
    ∃ a, ρ.ends a = k := by
  have hsub : Finset.univ.image ρ.ends ⊆ Finset.Icc 1 (2 * n) := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    have := ρ.range a
    simp only [Finset.mem_Icc]; exact ⟨this.1, this.2⟩
  have hcard : (Finset.Icc 1 (2 * n)).card ≤ (Finset.univ.image ρ.ends).card := by
    have hinj : Function.Injective ρ.ends := ρ.inj
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Nat.card_Icc]; omega
  have := Finset.eq_of_subset_of_card_le hsub hcard
  have hk : k ∈ Finset.Icc 1 (2 * n) := Finset.mem_Icc.2 ⟨hk1, hk2⟩
  rw [← this] at hk
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hk
  exact ⟨a, ha⟩

theorem len_le_deg (ρ : RankRep n) (v : Fin n) : ρ.r v - ρ.l v ≤ 2 * ρ.graph.degree v + 1 := by
  set E := Finset.univ.filter (fun a => ρ.l v < ρ.ends a ∧ ρ.ends a < ρ.r v) with hE
  have h1 : ρ.r v - ρ.l v - 1 ≤ E.card := by
    have hsub : Finset.Ioo (ρ.l v) (ρ.r v) ⊆ E.image ρ.ends := by
      intro k hk
      rw [Finset.mem_Ioo] at hk
      have hl := ρ.range (Sum.inl v)
      have hr := ρ.range (Sum.inr v)
      simp only [RankRep.ends, endsOf, Sum.elim_inl, Sum.elim_inr] at hl hr
      obtain ⟨a, ha⟩ := rank_surj ρ k (by omega) (by omega)
      exact Finset.mem_image.2 ⟨a, by simp [hE, ha, hk], ha⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Ioo] at this
    exact this.trans Finset.card_image_le
  have h2 : E ⊆ Finset.univ.filter (fun a => ρ.graph.Adj v (owner a)) := by
    intro a ha
    simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    have hlt := ρ.lt
    rcases a with u | u
    · simp only [RankRep.ends, endsOf, Sum.elim_inl] at ha
      have := hlt u
      refine ⟨fun h => ?_, ?_⟩
      · simp only [owner, Sum.elim_inl, id] at h; subst h; omega
      · simp only [owner, Sum.elim_inl, id, RankRep.toRep, max_le_iff, le_min_iff]
        have := hlt v
        omega
    · simp only [RankRep.ends, endsOf, Sum.elim_inr] at ha
      have := hlt u
      refine ⟨fun h => ?_, ?_⟩
      · simp only [owner, Sum.elim_inr, id] at h; subst h; omega
      · simp only [owner, Sum.elim_inr, id, RankRep.toRep, max_le_iff, le_min_iff]
        have := hlt v
        omega
  have h3 : (Finset.univ.filter (fun a => ρ.graph.Adj v (owner a))).card =
      2 * ρ.graph.degree v := by
    rw [card_filter_sum']
    simp only [owner, Sum.elim_inl, Sum.elim_inr, id]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    rw [two_mul]
    congr 1 <;> congr 1 <;> ext <;> simp
  have := Finset.card_le_card h2
  omega

theorem lemma_4_1_core (ρ : RankRep n) :
    (∀ v, ρ.r v - ρ.l v ≤ 2 * ρ.graph.degree v + 1) ∧
    (∀ v, 2 ≤ ρ.r v - ρ.l v → 1 ≤ ρ.graph.degree v ∧ ρ.r v - ρ.l v ≤ 3 * ρ.graph.degree v) ∧
    ∑ v ∈ Finset.univ.filter (fun v => 2 ≤ ρ.r v - ρ.l v), (ρ.r v - ρ.l v) ≤
      6 * ρ.graph.edgeFinset.card := by
  have h1 := len_le_deg ρ
  have h2 : ∀ v, 2 ≤ ρ.r v - ρ.l v → 1 ≤ ρ.graph.degree v ∧
      ρ.r v - ρ.l v ≤ 3 * ρ.graph.degree v := by
    intro v hv; have := h1 v; omega
  refine ⟨h1, h2, ?_⟩
  calc ∑ v ∈ Finset.univ.filter (fun v => 2 ≤ ρ.r v - ρ.l v), (ρ.r v - ρ.l v)
      ≤ ∑ v ∈ Finset.univ.filter (fun v => 2 ≤ ρ.r v - ρ.l v), 3 * ρ.graph.degree v :=
        Finset.sum_le_sum (fun v hv => (h2 v (Finset.mem_filter.1 hv).2).2)
    _ ≤ ∑ v, 3 * ρ.graph.degree v := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = 6 * ρ.graph.edgeFinset.card := by
        rw [← Finset.mul_sum, SimpleGraph.sum_degrees_eq_twice_card_edges]; ring

end IntervalMaxCutEPTAS.MA

open IntervalMaxCutEPTAS.Scheme

theorem solution {n : ℕ} (ρ : RankRep n) :
    (∀ v, ρ.r v - ρ.l v ≤ 2 * ρ.graph.degree v + 1) ∧
    (∀ v, 2 ≤ ρ.r v - ρ.l v → 1 ≤ ρ.graph.degree v ∧ ρ.r v - ρ.l v ≤ 3 * ρ.graph.degree v) ∧
    ∑ v ∈ Finset.univ.filter (fun v => 2 ≤ ρ.r v - ρ.l v), (ρ.r v - ρ.l v) ≤
      6 * ρ.graph.edgeFinset.card :=
  IntervalMaxCutEPTAS.MA.lemma_4_1_core ρ

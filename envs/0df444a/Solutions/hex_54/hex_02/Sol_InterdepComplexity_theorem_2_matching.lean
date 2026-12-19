-- Prove2me | solution 1 for InterdepComplexity.theorem_2_matching
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:19:59.822627+00:00
-- url     : https://prove2.me/submissions/63ce4227-2938-44f8-bc85-bf5c4eef3ebd

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_d7.hex_38.Def_InterdepComplexity_Reformulations
import Theorems.hex_36.hex_89.Thm_InterdepComplexity_theorem_2_hypergraph
import Theorems.hex_d5.hex_4c.Thm_InterdepComplexity_lemma_4_4

set_option autoImplicit false

/-! # Proof of Theorem 2: perfect matchings of the `k = 2` hypergraph as graph matchings -/

namespace InterdepComplexity.T2M

open Classical InterdepComplexity

variable {n : ℕ}

/-- A hyperedge of `E'''` has exactly one vertex outside `E'`. -/
theorem unique_free {E : Set (Finset (Profile n 2))} {E1 : Finset (Profile n 2)}
    (hE1 : ∀ s, s ∈ E1 ↔ {s} ∈ E)
    (hsing : ∀ e ∈ E, e.card = 2 → ∃ s ∈ e, {s} ∈ E) {e : Finset (Profile n 2)} (he : e ∈ E)
    (h2 : e.card = 2) (hfree : ∃ s ∈ e, s ∉ E1) : ∃! s, s ∈ e ∧ s ∉ E1 := by
  obtain ⟨s, hs, hsE⟩ := hfree
  refine ⟨s, ⟨hs, hsE⟩, ?_⟩
  rintro t ⟨ht, htE⟩
  by_contra hts
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
  obtain ⟨u, hu, huE⟩ := hsing _ he h2
  have huE1 : u ∈ E1 := (hE1 u).2 huE
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht hu
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hu with rfl | rfl <;>
    first | exact hts rfl | exact hsE huE1 | exact htE huE1 | exact hab rfl | exact hab.symm rfl

theorem matching_iff {E : Set (Finset (Profile n 2))} {E1 : Finset (Profile n 2)}
    (hE1 : ∀ s, s ∈ E1 ↔ {s} ∈ E) (hcard : ∀ e ∈ E, e.card ≤ 2)
    (hsing : ∀ e ∈ E, e.card = 2 → ∃ s ∈ e, {s} ∈ E) :
    (∃ M : Set (Finset (Profile n 2)), IsPerfectMatching E M) ↔
      ∃ M : Finset (Finset (Profile n 2)),
        (∀ e ∈ M, e ∈ E ∧ e.card = 2 ∧ ∃ s ∈ e, s ∉ E1) ∧
        (∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → Disjoint e e') ∧
        M.card = Fintype.card (Profile n 2) - E1.card := by
  have hfc : (Finset.univ.filter (fun s : Profile n 2 => s ∉ E1)).card =
      Fintype.card (Profile n 2) - E1.card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Profile n 2)))
      (fun s => s ∈ E1)
    have h' : (Finset.univ.filter (fun s : Profile n 2 => s ∈ E1)) = E1 := by ext; simp
    rw [h', Finset.card_univ] at h
    omega
  constructor
  · rintro ⟨M, hME, hM⟩
    let f : Profile n 2 → Finset (Profile n 2) := fun v => Classical.choose (hM v).exists
    have hf : ∀ v, f v ∈ M ∧ v ∈ f v := fun v => Classical.choose_spec (hM v).exists
    have hfu : ∀ v e, e ∈ M → v ∈ e → e = f v := fun v e he hv =>
      (hM v).unique ⟨he, hv⟩ (hf v)
    have hf3 : ∀ v, v ∉ E1 → f v ∈ E ∧ (f v).card = 2 ∧ ∃ s ∈ f v, s ∉ E1 := by
      intro v hv
      have hE := hME (hf v).1
      refine ⟨hE, ?_, v, (hf v).2, hv⟩
      have hc := hcard _ hE
      have hpos : 0 < (f v).card := Finset.card_pos.2 ⟨v, (hf v).2⟩
      by_contra h2
      have h1 : (f v).card = 1 := by omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
      have hva : v = a := by have := (hf v).2; rw [ha] at this; simpa using this
      rw [ha, ← hva] at hE
      exact hv ((hE1 v).2 hE)
    refine ⟨(Finset.univ.filter (fun s => s ∉ E1)).image f, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
      exact hf3 v (Finset.mem_filter.1 hv).2
    · intro e he e' he' hne
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 he'
      rw [Finset.disjoint_left]
      intro s hs hs'
      exact hne ((hfu s _ (hf v).1 hs).trans (hfu s _ (hf w).1 hs').symm)
    · rw [Finset.card_image_of_injOn, hfc]
      intro v hv w hw hvw
      have hv' := (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
      have hw' := (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).2
      obtain ⟨hE, h2, hfr⟩ := hf3 v hv'
      have hu := unique_free hE1 hsing hE h2 hfr
      exact hu.unique ⟨(hf v).2, hv'⟩ ⟨by rw [hvw]; exact (hf w).2, hw'⟩
  · rintro ⟨M, hM3, hdis, hcardM⟩
    have hg : ∀ e ∈ M, ∃! s, s ∈ e ∧ s ∉ E1 := fun e he =>
      unique_free hE1 hsing (hM3 e he).1 (hM3 e he).2.1 (hM3 e he).2.2
    let g : Finset (Profile n 2) → Profile n 2 := fun e =>
      if h : e ∈ M then Classical.choose (hg e h).exists else Classical.arbitrary _
    have hgs : ∀ e ∈ M, g e ∈ e ∧ g e ∉ E1 := fun e he => by
      simp only [g, dif_pos he]; exact Classical.choose_spec (hg e he).exists
    have hmem : ∀ e ∈ M, ∀ e' ∈ M, ∀ s, s ∈ e → s ∈ e' → e = e' := by
      intro e he e' he' s hs hs'
      by_contra hne
      exact Finset.disjoint_left.1 (hdis e he e' he' hne) hs hs'
    have hinj : Set.InjOn g M := by
      intro e he e' he' hee
      exact hmem e he e' he' (g e) (hgs e he).1 (by rw [hee]; exact (hgs e' he').1)
    have himg : M.image g = Finset.univ.filter (fun s => s ∉ E1) := by
      apply Finset.eq_of_subset_of_card_le
      · intro s hs
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hs
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hgs e he).2⟩
      · rw [Finset.card_image_of_injOn hinj, hfc, hcardM]
    have hcov : ∀ v, v ∉ E1 → ∃ e ∈ M, v ∈ e := by
      intro v hv
      have : v ∈ M.image g := by rw [himg]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 this
      exact ⟨e, he, (hgs e he).1⟩
    refine ⟨(↑M : Set (Finset (Profile n 2))) ∪
      {e | ∃ v, v ∈ E1 ∧ e = {v} ∧ ∀ e' ∈ M, v ∉ e'}, ?_, fun v => ?_⟩
    · rintro e (he | ⟨v, hv, rfl, -⟩)
      · exact (hM3 e he).1
      · exact (hE1 v).1 hv
    · by_cases hc : ∃ e ∈ M, v ∈ e
      · obtain ⟨e0, he0, hv0⟩ := hc
        refine ⟨e0, ⟨Or.inl he0, hv0⟩, ?_⟩
        rintro e ⟨he | ⟨w, -, rfl, hw⟩, hve⟩
        · exact hmem e he e0 he0 v hve hv0
        · simp only [Finset.mem_singleton] at hve
          subst hve
          exact absurd hv0 (hw e0 he0)
      · push Not at hc
        have hvE : v ∈ E1 := by
          by_contra hv
          obtain ⟨e, he, hve⟩ := hcov v hv
          exact hc e he hve
        refine ⟨{v}, ⟨Or.inr ⟨v, hvE, rfl, hc⟩, Finset.mem_singleton_self v⟩, ?_⟩
        rintro e ⟨he | ⟨w, -, rfl, -⟩, hve⟩
        · exact absurd hve (hc e he)
        · simp only [Finset.mem_singleton] at hve
          rw [hve]

end InterdepComplexity.T2M

open Classical in
open InterdepComplexity in
theorem solution {n : ℕ} (ρ : Fin n → Profile n 2 → ℝ)
    (hρ : ∀ i s, 0 < ρ i s) (σ : SignalOrders n 2)
    (hasym : ∀ i r t t', σ i r t t' → ¬ σ i r t' t) (γ : ℝ) (hγ : 1 ≤ γ) :
    (∀ e ∈ detHyperedges ρ σ γ, e.card = 2 →
      (∃ s ∈ e, {s} ∉ detHyperedges ρ σ γ) →
        ∃! s, s ∈ e ∧ {s} ∉ detHyperedges ρ σ γ) ∧
    ((∃ x ∈ detTruthful σ, ratioD ρ x ≤ γ) ↔
      ∃ M : Finset (Finset (Profile n 2)),
        (∀ e ∈ M, e ∈ detHyperedges ρ σ γ ∧ e.card = 2 ∧
          ∃ s ∈ e, {s} ∉ detHyperedges ρ σ γ) ∧
        (∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → Disjoint e e') ∧
        M.card = Fintype.card (Profile n 2) -
          (Finset.univ.filter (fun s => {s} ∈ detHyperedges ρ σ γ)).card) := by
  obtain ⟨hcard, -, hsing⟩ := InterdepComplexity.theorem_2_hypergraph ρ σ hasym γ
  set E := InterdepComplexity.detHyperedges ρ σ γ with hE
  set E1 : Finset (InterdepComplexity.Profile n 2) := Finset.univ.filter (fun s => {s} ∈ E) with hE1d
  have hE1 : ∀ s, s ∈ E1 ↔ {s} ∈ E := fun s => by simp [hE1d]
  have hiff : ∀ s, ({s} ∉ E) ↔ s ∉ E1 := fun s => by rw [hE1]
  refine ⟨fun e he h2 hfr => ?_, ?_⟩
  · simp only [hiff] at hfr ⊢
    exact InterdepComplexity.T2M.unique_free hE1 hsing he h2 hfr
  · rw [InterdepComplexity.lemma_4_4 ρ hρ σ γ hγ, InterdepComplexity.T2M.matching_iff hE1 hcard hsing]
    simp only [hiff]

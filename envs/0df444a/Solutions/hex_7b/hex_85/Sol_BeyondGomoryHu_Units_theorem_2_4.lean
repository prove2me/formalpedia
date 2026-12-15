-- Prove2me | solution 1 for BeyondGomoryHu.Units.theorem_2_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:36:09.720816+00:00
-- url     : https://prove2.me/submissions/e705d831-7cad-4fdc-bdc9-c7022cf1c8ee

import Mathlib
import Definitions.hex_f3.hex_f3.Def_BeyondGomoryHu_Units_Hierarchy

set_option autoImplicit false

open BeyondGomoryHu.Units

section CutBasics
variable {V : Type} [Fintype V] [DecidableEq V]

theorem bgh_cap_eq_sum (G : WGraph V) (A : Finset V) :
    cap G A = ∑ a, ∑ b, if a ∈ A ∧ b ∉ A then G.w a b else 0 := by
  unfold cap
  have h1 : ∀ a ∈ A, ∑ b ∈ Aᶜ, G.w a b = ∑ b, if a ∈ A ∧ b ∉ A then G.w a b else 0 := by
    intro a ha
    refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
    · intro b hb
      simp at hb
      simp [hb]
    · intro b hb
      simp [ha, Finset.mem_compl.mp hb]
  rw [Finset.sum_congr rfl h1]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro a _ ha
  simp [ha]

theorem bgh_cap_submod (G : WGraph V) (A B : Finset V) :
    cap G (A ∩ B) + cap G (A ∪ B) ≤ cap G A + cap G B := by
  simp only [bgh_cap_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro a _
  apply Finset.sum_le_sum; intro b _
  simp only [Finset.mem_inter, Finset.mem_union]
  by_cases h1 : a ∈ A <;> by_cases h2 : a ∈ B <;> by_cases h3 : b ∈ A <;>
    by_cases h4 : b ∈ B <;> simp [h1, h2, h3, h4]

theorem bgh_cap_compl (G : WGraph V) (A : Finset V) : cap G Aᶜ = cap G A := by
  simp only [bgh_cap_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [G.symm b a]
  simp only [Finset.mem_compl, not_not]
  by_cases h1 : a ∈ A <;> by_cases h2 : b ∈ A <;> simp [h1, h2]

theorem bgh_isCut_of {S A : Finset V} {p q : V} (hp : p ∈ S) (hpA : p ∈ A) (hq : q ∈ S)
    (hqA : q ∉ A) : IsCut S A :=
  ⟨⟨p, by simp [hp, hpA]⟩, ⟨q, by simp [hq, hqA]⟩⟩

theorem bgh_isCut_compl {S A : Finset V} (h : IsCut S A) : IsCut S Aᶜ := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := h
  simp only [Finset.mem_inter, Finset.mem_sdiff] at hp hq
  exact bgh_isCut_of hq.1 (by simp [hq.2]) hp.2 (by simp [hp.1])

theorem bgh_isMincut_compl {G : WGraph V} {S A : Finset V} (h : IsMincut G S A) :
    IsMincut G S Aᶜ :=
  ⟨bgh_isCut_compl h.1, fun B hB => by rw [bgh_cap_compl]; exact h.2 B hB⟩

theorem bgh_uncross {G : WGraph V} {S A B : Finset V} (hA : IsMincut G S A)
    (hB : IsMincut G S B) (h1 : IsCut S (A ∩ B)) (h2 : IsCut S (A ∪ B)) :
    IsMincut G S (A ∩ B) ∧ IsMincut G S (A ∪ B) := by
  have := bgh_cap_submod G A B
  have a1 := hA.2 _ h1
  have a2 := hA.2 _ h2
  have b1 := hB.2 _ h1
  have b2 := hB.2 _ h2
  refine ⟨⟨h1, fun C hC => ?_⟩, ⟨h2, fun C hC => ?_⟩⟩
  · have := hA.2 C hC
    have := hB.2 C hC
    omega
  · have := hA.2 C hC
    have := hB.2 C hC
    omega

end CutBasics

section T24
variable {V : Type} [Fintype V] [DecidableEq V]

theorem bgh_core {G : WGraph V} {S A B A' : Finset V} (hA : IsMincut G S A)
    (hB : IsMincut G S B) (hA' : IsMincut G S A') (hAB : A ∩ S = B ∩ S) {p q : V}
    (hp : p ∈ S) (hpA : p ∈ A) (hpA' : p ∈ A') (hq : q ∈ S) (hqA : q ∉ A) (hqA' : q ∉ A') :
    IsMincut G S (B ∪ (A' ∩ A)) ∧ (B ∪ (A' ∩ A)) ∩ S = A ∩ S := by
  have hBS : ∀ z ∈ S, (z ∈ B ↔ z ∈ A) := by
    intro z hz
    have := Finset.ext_iff.mp hAB z
    simp only [Finset.mem_inter, hz, and_true] at this
    exact this.symm
  have hpB : p ∈ B := (hBS p hp).2 hpA
  have hqB : q ∉ B := fun h => hqA ((hBS q hq).1 h)
  have h1 := (bgh_uncross hA' hA (bgh_isCut_of hp (by simp [hpA, hpA']) hq (by simp [hqA]))
    (bgh_isCut_of hp (by simp [hpA]) hq (by simp [hqA, hqA']))).1
  have h2 := (bgh_uncross hB h1 (bgh_isCut_of hp (by simp [hpA, hpA', hpB]) hq (by simp [hqA]))
    (bgh_isCut_of hp (by simp [hpB]) hq (by simp [hqA, hqB]))).2
  refine ⟨h2, ?_⟩
  ext z
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨h | h, hz⟩
    · exact ⟨(hBS z hz).1 h, hz⟩
    · exact ⟨h.2, hz⟩
  · rintro ⟨h, hz⟩
    exact ⟨Or.inl ((hBS z hz).2 h), hz⟩

theorem bgh_claim {G : WGraph V} {S A B A' : Finset V} (hA : IsMincut G S A)
    (hB : IsMincut G S B) (hA' : IsMincut G S A') (hAB : A ∩ S = B ∩ S) {x y : V}
    (hxA : x ∈ A) (hyA : y ∈ A) (hxB : x ∉ B) (hyB : y ∉ B) (hx : x ∈ A') (hy : y ∉ A') :
    ∃ X, IsMincut G S X ∧ X ∩ S = A ∩ S ∧ ¬ (x ∈ X ↔ y ∈ X) := by
  have d1 : ∀ p q, p ∈ S → p ∈ A → p ∈ A' → q ∈ S → q ∉ A → q ∉ A' →
      ∃ X, IsMincut G S X ∧ X ∩ S = A ∩ S ∧ ¬ (x ∈ X ↔ y ∈ X) := by
    intro p q hp hpA hpA' hq hqA hqA'
    obtain ⟨h1, h2⟩ := bgh_core hA hB hA' hAB hp hpA hpA' hq hqA hqA'
    refine ⟨_, h1, h2, ?_⟩
    simp [hxA, hyA, hxB, hyB, hx, hy]
  have d2 : ∀ p q, p ∈ S → p ∈ A → p ∉ A' → q ∈ S → q ∉ A → q ∈ A' →
      ∃ X, IsMincut G S X ∧ X ∩ S = A ∩ S ∧ ¬ (x ∈ X ↔ y ∈ X) := by
    intro p q hp hpA hpA' hq hqA hqA'
    obtain ⟨h1, h2⟩ := bgh_core hA hB (bgh_isMincut_compl hA') hAB hp hpA
      (by simp [hpA']) hq hqA (by simp [hqA'])
    refine ⟨_, h1, h2, ?_⟩
    simp [hxA, hyA, hxB, hyB, hx, hy]
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hA.1
  obtain ⟨⟨p', hp'⟩, ⟨q', hq'⟩⟩ := hA'.1
  simp only [Finset.mem_inter, Finset.mem_sdiff] at hp hq hp' hq'
  by_cases e1 : p ∈ A' <;> by_cases e2 : q ∈ A'
  · by_cases e3 : q' ∈ A
    · exact d2 q' q hq'.1 e3 hq'.2 hq.1 hq.2 e2
    · exact d1 p q' hp.2 hp.1 e1 hq'.1 e3 hq'.2
  · exact d1 p q hp.2 hp.1 e1 hq.1 hq.2 e2
  · exact d2 p q hp.2 hp.1 e1 hq.1 hq.2 e2
  · by_cases e3 : p' ∈ A
    · exact d1 p' q hp'.2 e3 hp'.1 hq.1 hq.2 e2
    · exact d2 p p' hp.2 hp.1 e1 hp'.2 e3 hp'.1

theorem bgh_normalize {G : WGraph V} {S A : Finset V} {S₁ : Set V} (hS₁ : S₁ ⊆ (S : Set V))
    (hA : IsMincut G S A) (hi : InducesSide S A S₁) :
    ∃ A₀, IsMincut G S A₀ ∧ ((A₀ ∩ S : Finset V) : Set V) = S₁ ∧
      ∀ z, (OnSide S A S₁ z ↔ z ∈ A₀) := by
  by_cases h : ((A ∩ S : Finset V) : Set V) = S₁
  · exact ⟨A, hA, h, fun z => by simp [OnSide, h]⟩
  · have h' : ((A ∩ S : Finset V) : Set V) = (S : Set V) \ S₁ := hi.resolve_left h
    refine ⟨Aᶜ, bgh_isMincut_compl hA, ?_, fun z => (iff_false_right h).trans Finset.mem_compl.symm⟩
    ext z
    have hz := Set.ext_iff.mp h' z
    simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, Set.mem_sdiff] at hz
    simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_compl]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      exact h1 (hz.2 ⟨h2, h3⟩).1
    · intro h3
      have h2 : z ∈ S := hS₁ h3
      exact ⟨fun h1 => (hz.1 ⟨h1, h2⟩).2 h3, h2⟩

end T24

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : WGraph V) (hG : G.Connected) (S : Finset V)
    (hS : 2 ≤ S.card) {N : Type} [Fintype N] (K : Carcass V N) (hK : IsSkeleton G S K)
    (u v : V) (C : Set (Sym2 N)) (hC : IsCanonicalCut K.H C)
    (hd : DistinguishedByCut G S K C u ∨ DistinguishedByCut G S K C v)
    (hns : ∀ A : Finset V, Represents G S K C A → (u ∈ A ↔ v ∈ A)) :
    SEquiv G S u v := by
  have key : ∃ A B : Finset V, IsMincut G S A ∧ IsMincut G S B ∧ A ∩ S = B ∩ S ∧
      (∀ X, IsMincut G S X → X ∩ S = A ∩ S → (u ∈ X ↔ v ∈ X)) ∧ u ∈ A ∧ u ∉ B := by
    have gen : ∀ w, DistinguishedByCut G S K C w → ∃ A B : Finset V, IsMincut G S A ∧
        IsMincut G S B ∧ A ∩ S = B ∩ S ∧
        (∀ X, IsMincut G S X → X ∩ S = A ∩ S → (u ∈ X ↔ v ∈ X)) ∧ w ∈ A ∧ w ∉ B := by
      rintro w ⟨c, A, B, hA, hB, hiA, hiB, hoA, hoB⟩
      have hsub : sideTerms K C c ⊆ (S : Set V) := by
        rintro s ⟨d, -, hs⟩
        exact hK.2.1 d hs
      obtain ⟨A₀, hA₀, hA₀S, hA₀o⟩ := bgh_normalize hsub hA hiA
      obtain ⟨B₀, hB₀, hB₀S, hB₀o⟩ := bgh_normalize hsub hB hiB
      refine ⟨A₀, B₀, hA₀, hB₀, Finset.coe_injective (hA₀S.trans hB₀S.symm), ?_,
        (hA₀o w).1 hoA, fun h => hoB ((hB₀o w).2 h)⟩
      intro X hX hXS
      exact hns X ⟨hX, c, by rw [hXS, hA₀S]⟩
    rcases hd with hd | hd
    · exact gen u hd
    · obtain ⟨A, B, hA, hB, hAB, hX, h1, h2⟩ := gen v hd
      refine ⟨A, B, hA, hB, hAB, hX, (hX A hA rfl).2 h1, fun h => h2 ((hX B hB hAB.symm).1 h)⟩
  obtain ⟨A, B, hA, hB, hAB, hX, huA, huB⟩ := key
  have hvA : v ∈ A := (hX A hA rfl).1 huA
  have hvB : v ∉ B := fun h => huB ((hX B hB hAB.symm).2 h)
  intro A' hA'
  by_contra hne
  by_cases hu : u ∈ A'
  · have hv : v ∉ A' := fun h => hne ⟨fun _ => h, fun _ => hu⟩
    obtain ⟨X, hX1, hX2, hX3⟩ := bgh_claim hA hB hA' hAB huA hvA huB hvB hu hv
    exact hX3 (hX X hX1 hX2)
  · have hv : v ∈ A' := by
      by_contra h
      exact hne ⟨fun h' => absurd h' hu, fun h' => absurd h' h⟩
    obtain ⟨X, hX1, hX2, hX3⟩ := bgh_claim hA hB hA' hAB hvA huA hvB huB hv hu
    exact hX3 (hX X hX1 hX2).symm

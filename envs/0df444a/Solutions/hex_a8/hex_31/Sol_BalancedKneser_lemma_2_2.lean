-- Prove2me | solution 1 for BalancedKneser.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T22:12:55.954203+00:00
-- url     : https://prove2.me/submissions/c97e5abc-0067-4b7a-b78f-e513bf6a126c

import Mathlib
import Definitions.hex_1e.hex_94.Def_BalancedKneser_KG
import Definitions.hex_bf.hex_fc.Def_BalancedKneser_rejectionFamilyFirst

open BalancedKneser

lemma bk22_compl_card {n : ℕ} (A : Finset (Fin (2 * n))) (hA : A.card = n) :
    (Finset.univ \ A).card = n := by
  rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]; omega

lemma bk22_lt_first {n c : ℕ} (u : Finset (Fin (2 * n)) → ℝ) (hu : Monotone u)
    (A B : Finset (Fin (2 * n))) (hA : A.card = n) (hB : B.card = n) (hAB : (A ∩ B).card ≤ c)
    (hrej : ¬ AcceptsEF c u A (Finset.univ \ A)) : u A < u B := by
  by_contra h
  push Not at h
  apply hrej
  refine ⟨(Finset.univ \ A) \ B, Finset.sdiff_subset, ?_, ?_⟩
  · have e : (Finset.univ \ A) \ B = (A ∪ B)ᶜ := by ext; simp
    rw [e, Finset.card_compl, Fintype.card_fin]
    have := Finset.card_union_add_card_inter A B
    omega
  · exact (hu (fun x => by simp)).trans h

lemma bk22_lt_second {n c : ℕ} (u : Finset (Fin (2 * n)) → ℝ) (hu : Monotone u)
    (A B : Finset (Fin (2 * n))) (hAB : (A ∩ B).card ≤ c)
    (hrej : ¬ AcceptsEF c u (Finset.univ \ A) A) : u (Finset.univ \ A) < u (Finset.univ \ B) := by
  by_contra h
  push Not at h
  apply hrej
  refine ⟨A ∩ B, Finset.inter_subset_left, hAB, ?_⟩
  exact (hu (fun x => by simp)).trans h

lemma bk22_indep_first (n c : ℕ) (u : Finset (Fin (2 * n)) → ℝ) (hu : Monotone u) :
    (Gnr n (c + 1)).IsIndepSet (rejectionFamilyFirst c u) := by
  intro A hA B hB hne hadj
  have hc : (A.1 ∩ B.1).card ≤ c := by have := hadj.2; omega
  have h1 := bk22_lt_first u hu A.1 B.1 A.2 B.2 hc hA
  have h2 := bk22_lt_first u hu B.1 A.1 B.2 A.2 (by rwa [Finset.inter_comm]) hB
  linarith

lemma bk22_indep_second (n c : ℕ) (u : Finset (Fin (2 * n)) → ℝ) (hu : Monotone u) :
    (Gnr n (c + 1)).IsIndepSet (rejectionFamilySecond c u) := by
  intro A hA B hB hne hadj
  have hc : (A.1 ∩ B.1).card ≤ c := by have := hadj.2; omega
  have h1 := bk22_lt_second u hu A.1 B.1 hc hA
  have h2 := bk22_lt_second u hu B.1 A.1 (by rwa [Finset.inter_comm]) hB
  linarith

lemma bk22_real_first (n c : ℕ) (hc : 1 ≤ c) (hcn : c < n) (F : Set (KSet (2 * n) n))
    (hF : (Gnr n (c + 1)).IsIndepSet F) :
    ∃ u : Finset (Fin (2 * n)) → ℝ, Monotone u ∧ u ∅ = 0 ∧ (∀ S, u S = 0 ∨ u S = 1) ∧
      rejectionFamilyFirst c u = F := by
  classical
  let P : Finset (Fin (2 * n)) → Prop := fun S => S = ∅ ∨ ∃ A ∈ F, S ⊆ A.1
  have hPmono : ∀ S S', S ⊆ S' → P S' → P S := by
    rintro S S' hSS' (h | ⟨A, hA, hS'⟩)
    · subst h; left; exact Finset.subset_empty.mp hSS'
    · right; exact ⟨A, hA, hSS'.trans hS'⟩
  refine ⟨fun S => if P S then 0 else 1, ?_, by simp [P], ?_, ?_⟩
  · intro S S' hSS'
    simp only
    by_cases h' : P S'
    · rw [if_pos (hPmono S S' hSS' h'), if_pos h']
    · rw [if_neg h']; split_ifs <;> norm_num
  · intro S; simp only; split_ifs <;> simp
  · ext A
    simp only [rejectionFamilyFirst, Set.mem_ofPred_eq]
    constructor
    · intro hrej
      by_contra hAF
      apply hrej
      refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
      have hA : ¬ P A.1 := by
        rintro (h | ⟨B, hB, hAB⟩)
        · have := A.2; rw [h] at this; simp at this; omega
        · have : A.1 = B.1 := Finset.eq_of_subset_of_card_le hAB (by rw [A.2, B.2])
          exact hAF (Subtype.ext this ▸ hB)
      simp only [if_neg hA]
      split_ifs <;> norm_num
    · intro hAF ⟨T, hT, hTc, hle⟩
      have hPA : P A.1 := Or.inr ⟨A, hAF, le_rfl⟩
      simp only [if_pos hPA] at hle
      have hcardD : n - c ≤ ((Finset.univ \ A.1) \ T).card := by
        have := Finset.card_le_card_sdiff_add_card (s := Finset.univ \ A.1) (t := T)
        rw [bk22_compl_card A.1 A.2] at this; omega
      have hPD : P ((Finset.univ \ A.1) \ T) := by
        by_contra hn; rw [if_neg hn] at hle; norm_num at hle
      rcases hPD with h | ⟨B, hB, hDB⟩
      · rw [h] at hcardD; simp at hcardD; omega
      · have hsub : (Finset.univ \ A.1) \ T ⊆ (Finset.univ \ A.1) ∩ B.1 :=
          Finset.subset_inter (Finset.sdiff_subset) hDB
        have h1 := Finset.card_le_card hsub
        have h2 : ((Finset.univ \ A.1) ∩ B.1).card + (A.1 ∩ B.1).card = n := by
          have e : (Finset.univ \ A.1) ∩ B.1 = B.1 \ A.1 := by ext; simp; tauto
          rw [e, Finset.inter_comm, Finset.card_sdiff_add_card_inter, B.2]
        have hne : A ≠ B := by
          rintro rfl
          obtain ⟨x, hx⟩ : ((Finset.univ \ A.1) \ T).Nonempty := by
            rw [← Finset.card_pos]; omega
          have := hDB hx; simp at hx; exact hx.1 this
        exact hF hAF hB hne ⟨hne, by omega⟩

lemma bk22_real_second (n c : ℕ) (hc : 1 ≤ c) (hcn : c < n) (F : Set (KSet (2 * n) n))
    (hF : (Gnr n (c + 1)).IsIndepSet F) :
    ∃ u : Finset (Fin (2 * n)) → ℝ, Monotone u ∧ u ∅ = 0 ∧ (∀ S, u S = 0 ∨ u S = 1) ∧
      rejectionFamilySecond c u = F := by
  classical
  let P : Finset (Fin (2 * n)) → Prop := fun S => S = ∅ ∨ ∃ A ∈ F, S ⊆ Finset.univ \ A.1
  have hPmono : ∀ S S', S ⊆ S' → P S' → P S := by
    rintro S S' hSS' (h | ⟨A, hA, hS'⟩)
    · subst h; left; exact Finset.subset_empty.mp hSS'
    · right; exact ⟨A, hA, hSS'.trans hS'⟩
  refine ⟨fun S => if P S then 0 else 1, ?_, by simp [P], ?_, ?_⟩
  · intro S S' hSS'
    simp only
    by_cases h' : P S'
    · rw [if_pos (hPmono S S' hSS' h'), if_pos h']
    · rw [if_neg h']; split_ifs <;> norm_num
  · intro S; simp only; split_ifs <;> simp
  · ext A
    simp only [rejectionFamilySecond, Set.mem_ofPred_eq]
    constructor
    · intro hrej
      by_contra hAF
      apply hrej
      refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
      have hA : ¬ P (Finset.univ \ A.1) := by
        rintro (h | ⟨B, hB, hAB⟩)
        · have := bk22_compl_card A.1 A.2; rw [h] at this; simp at this; omega
        · have : Finset.univ \ A.1 = Finset.univ \ B.1 :=
            Finset.eq_of_subset_of_card_le hAB
              (by rw [bk22_compl_card A.1 A.2, bk22_compl_card B.1 B.2])
          have : A.1 = B.1 := by
            have h := congrArg (Finset.univ \ ·) this
            simpa using h
          exact hAF (Subtype.ext this ▸ hB)
      simp only [if_neg hA]
      split_ifs <;> norm_num
    · intro hAF ⟨T, hT, hTc, hle⟩
      have hPA : P (Finset.univ \ A.1) := Or.inr ⟨A, hAF, le_rfl⟩
      simp only [if_pos hPA] at hle
      have hcardD : n - c ≤ (A.1 \ T).card := by
        have := Finset.card_le_card_sdiff_add_card (s := A.1) (t := T)
        rw [A.2] at this; omega
      have hPD : P (A.1 \ T) := by
        by_contra hn; rw [if_neg hn] at hle; norm_num at hle
      rcases hPD with h | ⟨B, hB, hDB⟩
      · rw [h] at hcardD; simp at hcardD; omega
      · have hsub : A.1 \ T ⊆ A.1 \ B.1 := by
          intro x hx
          have := hDB hx
          simp at hx this ⊢; exact ⟨hx.1, this⟩
        have h1 := Finset.card_le_card hsub
        have h2 : (A.1 \ B.1).card + (A.1 ∩ B.1).card = n := by
          rw [Finset.card_sdiff_add_card_inter]; exact A.2
        have hne : A ≠ B := by
          rintro rfl
          obtain ⟨x, hx⟩ : (A.1 \ T).Nonempty := by
            rw [← Finset.card_pos]; omega
          have := hDB hx; simp at hx this; exact this hx.1
        exact hF hAF hB hne ⟨hne, by omega⟩

theorem solution (n c : ℕ) (hc : 1 ≤ c) (hcn : c < n) :
    (∀ F : Set (KSet (2 * n) n),
      (∃ u : Finset (Fin (2 * n)) → ℝ, Monotone u ∧ rejectionFamilyFirst c u = F) ↔
        (Gnr n (c + 1)).IsIndepSet F) ∧
    (∀ F : Set (KSet (2 * n) n),
      (∃ u : Finset (Fin (2 * n)) → ℝ, Monotone u ∧ rejectionFamilySecond c u = F) ↔
        (Gnr n (c + 1)).IsIndepSet F) ∧
    (∀ F : Set (KSet (2 * n) n), (Gnr n (c + 1)).IsIndepSet F →
      ∃ u : Finset (Fin (2 * n)) → ℝ, Monotone u ∧ u ∅ = 0 ∧ (∀ S, u S = 0 ∨ u S = 1) ∧
        rejectionFamilyFirst c u = F) ∧
    (∀ F : Set (KSet (2 * n) n), (Gnr n (c + 1)).IsIndepSet F →
      ∃ u : Finset (Fin (2 * n)) → ℝ, Monotone u ∧ u ∅ = 0 ∧ (∀ S, u S = 0 ∨ u S = 1) ∧
        rejectionFamilySecond c u = F) := by
  refine ⟨fun F => ⟨?_, ?_⟩, fun F => ⟨?_, ?_⟩, bk22_real_first n c hc hcn,
    bk22_real_second n c hc hcn⟩
  · rintro ⟨u, hu, rfl⟩; exact bk22_indep_first n c u hu
  · intro hF
    obtain ⟨u, hu, -, -, h⟩ := bk22_real_first n c hc hcn F hF
    exact ⟨u, hu, h⟩
  · rintro ⟨u, hu, rfl⟩; exact bk22_indep_second n c u hu
  · intro hF
    obtain ⟨u, hu, -, -, h⟩ := bk22_real_second n c hc hcn F hF
    exact ⟨u, hu, h⟩

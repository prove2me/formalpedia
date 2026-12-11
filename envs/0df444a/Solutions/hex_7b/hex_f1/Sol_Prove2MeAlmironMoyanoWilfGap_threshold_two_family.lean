-- Prove2me | solution 1 for Prove2MeAlmironMoyanoWilfGap.threshold_two_family
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T15:42:25.045882+00:00
-- url     : https://prove2.me/submissions/4c704f0a-1496-46ea-a305-e6587098b3bc

import Mathlib
import Definitions.hex_8d.hex_ca.Def_Prove2MeAlmironMoyanoWilfGap

open Prove2MeAlmironMoyanoWilfGap

lemma amwg_cond (D : Set ℕ) (c : ℕ) (h : Tail D c) (h2 : ∀ c' < c, ¬ Tail D c') :
    conductor D = c := by
  apply le_antisymm (Nat.sInf_le h)
  apply le_csInf ⟨c, h⟩
  intro b hb
  by_contra hlt
  exact h2 b (by omega) hb

lemma amwg_memT (m x : ℕ) : x ∈ T m ↔ x = 0 ∨ (m ≤ x ∧ x ≤ 2*m-2) ∨ 2*m ≤ x := by
  simp [T, Set.mem_union, Set.mem_Icc, Set.mem_Ici]
  tauto

/-- E a m = {0, a} ∪ [m, ∞) -/
def amwgE (a m : ℕ) : Set ℕ := {x | x = 0 ∨ x = a ∨ m ≤ x}

lemma amwg_E_small (a m : ℕ) (hm : 2 ≤ m) (ha : a + 1 < m) :
    conductor (amwgE a m) = m ∧
      leftCount (amwgE a m) = (insert 0 {a} : Finset ℕ).card := by
  have hc : conductor (amwgE a m) = m := by
    apply amwg_cond
    · intro n hn; exact Or.inr (Or.inr hn)
    · intro c hc ht
      rcases ht (m-1) (by omega) with h | h | h <;> omega
  refine ⟨hc, ?_⟩
  unfold leftCount
  rw [hc]
  have : amwgE a m ∩ Set.Iio m = ((insert 0 {a} : Finset ℕ) : Set ℕ) := by
    ext x; simp [amwgE]; omega
  rw [this, Set.ncard_coe_finset]

lemma amwg_E_top (m : ℕ) (hm : 3 ≤ m) :
    conductor (amwgE (m-1) m) = m-1 ∧ leftCount (amwgE (m-1) m) = 1 := by
  have hc : conductor (amwgE (m-1) m) = m-1 := by
    apply amwg_cond
    · intro n hn; simp only [amwgE, Set.mem_ofPred_eq]; omega
    · intro c hc ht
      rcases ht (m-2) (by omega) with h | h | h <;> omega
  refine ⟨hc, ?_⟩
  unfold leftCount
  rw [hc]
  have : amwgE (m-1) m ∩ Set.Iio (m-1) = (({0} : Finset ℕ) : Set ℕ) := by
    ext x; simp [amwgE]; omega
  rw [this, Set.ncard_coe_finset]; rfl

theorem solution (m : ℕ) (hm : 5 ≤ m) :
    let S := T m
    Prove2MeAlmironMoyanoWilfGap.Semigroup S ∧ multiplicity S=m ∧
    IsLeast {k | 0 < k ∧ 0 ≤ wilfValue S k} 2 ∧
    IsGreatest {v | ∃ g : ℕ, g ∉ S ∧ v=wilfValue (GapModule S g) 2} (4-(m : ℤ)) := by
  intro S
  have hS : ∀ x, x ∈ S ↔ x = 0 ∨ (m ≤ x ∧ x ≤ 2*m-2) ∨ 2*m ≤ x := amwg_memT m
  -- conductor and leftCount of S
  have hcS : conductor S = 2*m := by
    apply amwg_cond
    · intro n hn; rw [hS]; omega
    · intro c hc ht
      have := (hS _).1 (ht (2*m-1) (by omega)); omega
  have hLS : leftCount S = m := by
    unfold leftCount
    rw [hcS]
    have : S ∩ Set.Iio (2*m) = ((insert 0 (Finset.Icc m (2*m-2)) : Finset ℕ) : Set ℕ) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iio, Finset.coe_insert, Finset.coe_Icc,
        Set.mem_insert_iff, Set.mem_Icc, hS]
      omega
    rw [this, Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp; omega),
      Nat.card_Icc]
    omega
  refine ⟨⟨(hS 0).2 (Or.inl rfl), fun a ha b hb => ?_, 2*m, fun n hn => (hS n).2 (by omega)⟩,
    ?_, ⟨⟨by norm_num, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hS] at ha hb ⊢; omega
  · unfold Prove2MeAlmironMoyanoWilfGap.multiplicity
    apply le_antisymm
    · exact Nat.sInf_le ⟨by omega, (hS m).2 (by omega)⟩
    · apply le_csInf (⟨m, by omega, (hS m).2 (by omega)⟩ : ∃ x, 0 < x ∧ x ∈ S)
      rintro b ⟨hb0, hb⟩
      rw [hS] at hb; omega
  · unfold wilfValue; rw [hLS, hcS]; push_cast; omega
  · rintro k ⟨hk0, hk⟩
    unfold wilfValue at hk; rw [hLS, hcS] at hk; push_cast at hk
    by_contra h
    have : k = 1 := by omega
    subst this
    omega
  · refine ⟨1, fun h => by rw [hS] at h; omega, ?_⟩
    have hG : GapModule S 1 = amwgE 1 m := by
      ext x
      simp only [GapModule, Set.mem_union, Set.mem_ofPred_eq, amwgE, hS]
      constructor
      · rintro (h | ⟨s, hs, rfl⟩)
        · omega
        · omega
      · intro h
        by_cases hx : x = 2*m-1
        · right; exact ⟨2*m-2, by omega, by omega⟩
        by_cases hx1 : x = 1
        · right; exact ⟨0, by omega, by omega⟩
        left; omega
    obtain ⟨h1, h2⟩ := amwg_E_small 1 m (by omega) (by omega)
    rw [hG]; unfold wilfValue; rw [h1, h2]
    simp
  · rintro v ⟨g, hg, rfl⟩
    rw [hS] at hg
    have hG : GapModule S g = amwgE (if g = 2*m-1 then 0 else g) m := by
      ext x
      simp only [GapModule, Set.mem_union, Set.mem_ofPred_eq, amwgE, hS]
      constructor
      · rintro (h | ⟨s, hs, rfl⟩)
        · split_ifs <;> omega
        · split_ifs <;> omega
      · intro h
        by_cases hx : x = 2*m-1
        · right
          by_cases hg' : g = 2*m-1
          · exact ⟨0, by omega, by omega⟩
          · exact ⟨2*m-1-g, by omega, by omega⟩
        by_cases hx1 : x = g
        · right; exact ⟨0, by omega, by omega⟩
        left; split_ifs at h <;> omega
    rw [hG]
    unfold wilfValue
    by_cases h2 : g = 2*m-1
    · rw [if_pos h2]
      obtain ⟨h1, h3⟩ := amwg_E_small 0 m (by omega) (by omega)
      rw [h1, h3]; simp
    rw [if_neg h2]
    by_cases h3 : g = m-1
    · subst h3
      obtain ⟨h1, h4⟩ := amwg_E_top m (by omega)
      rw [h1, h4]; push_cast [show 1 ≤ m by omega]; omega
    · obtain ⟨h1, h4⟩ := amwg_E_small g m (by omega) (by omega)
      rw [h1, h4]
      have : (insert 0 {g} : Finset ℕ).card ≤ 2 := Finset.card_le_two
      push_cast; omega

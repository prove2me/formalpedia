-- Prove2me | solution 1 for LefebvreVariations.sunflower_two_three
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T18:11:27.649813+00:00
-- url     : https://prove2.me/submissions/65e01b67-6471-455e-a8b7-68b8c5216e04

import Mathlib
import Definitions.hex_79.hex_5a.Def_Erdos20_defs

open Erdos20

theorem sf23_inter_eq_singleton {α : Type} {A B : Set α} (hA : A.ncard = 2) (hB : B.ncard = 2)
    (hAB : A ≠ B) {x : α} (hxA : x ∈ A) (hxB : x ∈ B) : A ∩ B = {x} := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hyA, hyB⟩ => ?_, fun h => h ▸ ⟨hxA, hxB⟩⟩
  by_contra hyx
  have hpair : ({x, y} : Set α).ncard = 2 := Set.ncard_pair (Ne.symm hyx)
  have h1 : A = {x, y} := (Set.eq_of_subset_of_ncard_le (Set.insert_subset hxA
    (Set.singleton_subset_iff.2 hyA)) (by omega) (Set.finite_of_ncard_pos (by omega))).symm
  have h2 : B = {x, y} := (Set.eq_of_subset_of_ncard_le (Set.insert_subset hxB
    (Set.singleton_subset_iff.2 hyB)) (by omega) (Set.finite_of_ncard_pos (by omega))).symm
  exact hAB (h1.trans h2.symm)

theorem sf23_star {α : Type} {A B C : Set α} (hA : A.ncard = 2) (hB : B.ncard = 2)
    (hC : C.ncard = 2) (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C) {x : α}
    (hxA : x ∈ A) (hxB : x ∈ B) (hxC : x ∈ C) : IsSunflower ({A, B, C} : Set (Set α)) := by
  refine ⟨{x}, ?_⟩
  intro P hP Q hQ hPQ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP hQ
  rcases hP with rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hPQ
    | exact sf23_inter_eq_singleton ‹_› ‹_› hPQ ‹_› ‹_›

theorem sf23_disj {α : Type} {A B C : Set α} (hab : A ∩ B = ∅) (hac : A ∩ C = ∅)
    (hbc : B ∩ C = ∅) : IsSunflower ({A, B, C} : Set (Set α)) := by
  refine ⟨∅, ?_⟩
  intro P hP Q hQ hPQ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP hQ
  rcases hP with rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hPQ
    | assumption
    | (rw [Set.inter_comm]; assumption)

theorem sf23_upper {α : Type} (F : Set (Set α)) (hF : ∀ A ∈ F, A.ncard = 2)
    (h7 : 7 ≤ F.ncard) : ∃ S ⊆ F, S.ncard = 3 ∧ IsSunflower S := by
  by_contra hno
  push Not at hno
  have hfin : F.Finite := Set.finite_of_ncard_pos (by omega)
  have hdeg : ∀ x : α, {A | A ∈ F ∧ x ∈ A}.ncard ≤ 2 := by
    intro x
    by_contra h
    push Not at h
    obtain ⟨A, B, C, hA, hB, hC, hab, hac, hbc⟩ :=
      (Set.two_lt_ncard_iff (hfin.subset (fun _ h => h.1))).1 h
    refine hno {A, B, C} ?_ (Set.ncard_eq_three.2 ⟨A, B, C, hab, hac, hbc, rfl⟩)
      (sf23_star (hF A hA.1) (hF B hB.1) (hF C hC.1) hab hac hbc hA.2 hB.2 hC.2)
    intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl | rfl
    exacts [hA.1, hB.1, hC.1]
  have hkey : ∀ e ∈ F, ∃ N ⊆ F, N.ncard ≤ 3 ∧ ∀ A ∈ F, A ∉ N → e ∩ A = ∅ := by
    intro e he
    obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.1 (hF e he)
    refine ⟨{A | A ∈ F ∧ a ∈ A} ∪ {A | A ∈ F ∧ b ∈ A}, ?_, ?_, ?_⟩
    · exact Set.union_subset (fun _ h => h.1) (fun _ h => h.1)
    · have hu := Set.ncard_union_add_ncard_inter {A | A ∈ F ∧ a ∈ A} {A | A ∈ F ∧ b ∈ A}
        (hfin.subset (fun _ h => h.1)) (hfin.subset (fun _ h => h.1))
      have hi : 1 ≤ ({A | A ∈ F ∧ a ∈ A} ∩ {A | A ∈ F ∧ b ∈ A}).ncard := by
        rw [Nat.one_le_iff_ne_zero, Ne, Set.ncard_eq_zero
          ((hfin.subset (fun _ h => h.1)).inter_of_left _)]
        exact Set.nonempty_iff_ne_empty.1 ⟨{a, b}, ⟨he, by simp⟩, ⟨he, by simp⟩⟩
      have := hdeg a
      have := hdeg b
      omega
    · intro A hA hN
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and] at hN
      ext y
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro (rfl | rfl) hy
      exacts [hN.1 hA hy, hN.2 hA hy]
  have hne : ∀ A ∈ F, A ∩ A ≠ ∅ := by
    intro A hA h
    rw [Set.inter_self] at h
    have := hF A hA
    rw [h, Set.ncard_empty] at this
    omega
  obtain ⟨e1, he1⟩ := Set.nonempty_of_ncard_ne_zero (s := F) (by omega)
  obtain ⟨N1, hN1F, hN1, hN1d⟩ := hkey e1 he1
  have hG1 : 4 ≤ (F \ N1).ncard := by
    have := Set.ncard_sdiff_add_ncard_of_subset hN1F hfin
    omega
  obtain ⟨e2, he2F, he2N⟩ := Set.nonempty_of_ncard_ne_zero (s := F \ N1) (by omega)
  obtain ⟨N2, hN2F, hN2, hN2d⟩ := hkey e2 he2F
  have hG2 : 1 ≤ ((F \ N1) \ N2).ncard := by
    have := Set.le_ncard_sdiff N2 (F \ N1) (hfin.subset hN2F)
    omega
  obtain ⟨e3, ⟨he3F, he3N1⟩, he3N2⟩ := Set.nonempty_of_ncard_ne_zero (s := (F \ N1) \ N2)
    (by omega)
  have h12 := hN1d e2 he2F he2N
  have h13 := hN1d e3 he3F he3N1
  have h23 := hN2d e3 he3F he3N2
  have d12 : e1 ≠ e2 := fun h => hne e1 he1 (by rw [← h] at h12; exact h12)
  have d13 : e1 ≠ e3 := fun h => hne e1 he1 (by rw [← h] at h13; exact h13)
  have d23 : e2 ≠ e3 := fun h => hne e2 he2F (by rw [← h] at h23; exact h23)
  refine hno {e1, e2, e3} ?_ (Set.ncard_eq_three.2 ⟨e1, e2, e3, d12, d13, d23, rfl⟩)
    (sf23_disj h12 h13 h23)
  intro P hP
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
  rcases hP with rfl | rfl | rfl
  exacts [he1, he2F, he3F]

def sf23Edges : Finset (Finset (Fin 6)) :=
  {{0, 1}, {1, 2}, {0, 2}, {3, 4}, {4, 5}, {3, 5}}

theorem sf23_edges_card : ∀ a ∈ sf23Edges, a.card = 2 := by decide

theorem sf23_edges_noflower : ∀ a ∈ sf23Edges, ∀ b ∈ sf23Edges, ∀ c ∈ sf23Edges,
    a ≠ b → a ≠ c → b ≠ c → a ∩ b = a ∩ c → a ∩ b = b ∩ c → False := by
  intro a ha b hb c hc
  simp only [sf23Edges, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem sf23_lower (m : ℕ) (hm : ∀ {α : Type}, ∀ (F : Set (Set α)),
    ((∀ A ∈ F, A.ncard = 2) ∧ m ≤ F.ncard) → ∃ S ⊆ F, S.ncard = 3 ∧ IsSunflower S) :
    7 ≤ m := by
  classical
  by_contra hlt
  push Not at hlt
  let T : Set (Set (Fin 6)) := ↑(sf23Edges.image (fun a : Finset (Fin 6) => (a : Set (Fin 6))))
  have hmemT : ∀ A ∈ T, ∃ a ∈ sf23Edges, (a : Set (Fin 6)) = A := by
    intro A hA
    simpa [T] using hA
  have hT : T.ncard = 6 := by
    simp only [T, Set.ncard_coe_finset]
    rw [Finset.card_image_of_injective _ Finset.coe_injective]
    decide
  obtain ⟨S, hST, hS3, Y, hY⟩ := hm T ⟨fun A hA => by
    obtain ⟨a, ha, rfl⟩ := hmemT A hA
    rw [Set.ncard_coe_finset]
    exact sf23_edges_card a ha, by omega⟩
  obtain ⟨A, B, C, hab, hac, hbc, rfl⟩ := Set.ncard_eq_three.1 hS3
  obtain ⟨a, ha, rfl⟩ := hmemT A (hST (by simp))
  obtain ⟨b, hb, rfl⟩ := hmemT B (hST (by simp))
  obtain ⟨c, hc, rfl⟩ := hmemT C (hST (by simp))
  have e1 : (a : Set (Fin 6)) ∩ b = Y := hY (by simp : (a : Set (Fin 6)) ∈ _) (by simp : (b : Set (Fin 6)) ∈ _) hab
  have e2 : (a : Set (Fin 6)) ∩ c = Y := hY (by simp : (a : Set (Fin 6)) ∈ _) (by simp : (c : Set (Fin 6)) ∈ _) hac
  have e3 : (b : Set (Fin 6)) ∩ c = Y := hY (by simp : (b : Set (Fin 6)) ∈ _) (by simp : (c : Set (Fin 6)) ∈ _) hbc
  rw [← Finset.coe_inter] at e1 e2 e3
  refine sf23_edges_noflower a ha b hb c hc (fun h => hab (h ▸ rfl)) (fun h => hac (h ▸ rfl))
    (fun h => hbc (h ▸ rfl)) ?_ ?_
  · exact Finset.coe_injective (e1.trans e2.symm)
  · exact Finset.coe_injective (e1.trans e3.symm)

theorem solution : Erdos20.f 2 3 = 7 := by
  have h7 : 7 ∈ {m | ∀ {α : Type}, ∀ (F : Set (Set α)),
      ((∀ A ∈ F, A.ncard = 2) ∧ m ≤ F.ncard) → ∃ S ⊆ F, S.ncard = 3 ∧ IsSunflower S} :=
    fun F hF => sf23_upper F hF.1 hF.2
  exact le_antisymm (Nat.sInf_le h7) (le_csInf ⟨7, h7⟩ fun m hm => sf23_lower m hm)

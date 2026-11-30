-- Prove2me | solution 1 for ShiAuthentication.BA.main_theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:02:54.192188+00:00
-- url     : https://prove2.me/submissions/d3e7881c-8139-49bb-8473-c50c97346f8a

import Theorems.hex_dd.hex_32.Thm_ShiAuthentication_BA_broadcast_obstruction
import Theorems.hex_a8.hex_2b.Thm_ShiAuthentication_BA_ba_impossible_of_le_two_mul
import Theorems.hex_55.hex_19.Thm_ShiAuthentication_BA_bb_of_ba
import Theorems.hex_16.hex_1e.Thm_ShiAuthentication_BA_Gen_solvesBA_of_matchBound
import Theorems.hex_75.hex_e1.Thm_ShiAuthentication_BA_Gen_polytime_matchBound_exists

set_option autoImplicit false

open ShiAuthentication.BA

theorem ShiAuth_threeSet_iff_complete (n t : ℕ) (hn : 3 ≤ n) (h : n = 2 * t + 1)
    (G : AuthGraph n) : ThreeSetCondition G t ↔ G.IsComplete := by
  constructor
  · intro hG x y hxy
    by_contra hadj
    have ht1 : 1 ≤ t := by omega
    have hcard : t ≤ ((Finset.univ : Finset (Fin n)) \ {x, y}).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hxy]
      omega
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hcard
    have hxB : x ∉ B := fun hx => by
      have := hBsub hx; simp at this
    have hyB : y ∉ B := fun hy => by
      have := hBsub hy; simp at this
    obtain ⟨z, hz, ⟨a, ha⟩, -⟩ := hG {y} B {x}
      (Finset.disjoint_singleton_left.2 hyB)
      (by simpa [eq_comm] using hxy.symm)
      (Finset.disjoint_singleton_right.2 hxB)
      (by simp; omega) (by rw [hBcard]; omega) (by simp; omega)
      (by simp; omega) (by rw [hBcard]) (by simp; omega)
      (by rw [hBcard]; simp; omega)
    simp only [Finset.mem_singleton] at hz
    subst hz
    simp only [Finset.mem_inter, Finset.mem_singleton, AuthGraph.verifiers,
      Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨h1, rfl⟩ := ha
    exact hadj h1
  · intro hc A B C hAB hAC hBC hAlo hBlo hClo _ _ _ _
    have hA : A.Nonempty := Finset.card_pos.1 (by omega)
    have hB : B.Nonempty := Finset.card_pos.1 (by omega)
    have hC : C.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    obtain ⟨x, hx⟩ := hC
    have hxa : x ≠ a := fun h => Finset.disjoint_left.1 hAC ha (h ▸ hx)
    have hxb : x ≠ b := fun h => Finset.disjoint_left.1 hBC hb (h ▸ hx)
    refine ⟨x, hx, ⟨a, ?_⟩, ⟨b, ?_⟩⟩
    · simp [AuthGraph.verifiers, hc x a hxa, ha]
    · simp [AuthGraph.verifiers, hc x b hxb, hb]

theorem ShiAuth_exactRounds (mm : Finset (ℕ × ℕ) → ℕ) : (Gen.PiBA mm).ExactBARounds := by
  intro I v
  simp only [Gen.PiBA]
  split_ifs with h <;> simp [h]

theorem solution :
    (∀ n t : ℕ, 3 ≤ n → t < n → ∀ (G : AuthGraph n) (mode : Knowledge),
      (BAPossible mode t G ↔ (2 * t < n ∧ ThreeSetCondition G t)) ∧
      (n = 2 * t + 1 → (BAPossible mode t G ↔ G.IsComplete)) ∧
      (n ≤ 2 * t → ¬ BAPossible mode t G)) ∧
    ∃ P : Protocol Bool, PolyTimeLocal P ∧ P.ExactBARounds ∧
      ∀ n t : ℕ, 3 ≤ n → t < n → ∀ G : AuthGraph n, 2 * t < n → ThreeSetCondition G t →
        SolvesBA P .localTables t G (5 * (t + 1)) := by
  obtain ⟨mm, hmm, hpoly⟩ := Gen.polytime_matchBound_exists
  have key : ∀ n t : ℕ, 3 ≤ n → t < n → ∀ (G : AuthGraph n) (mode : Knowledge),
      (BAPossible mode t G ↔ (2 * t < n ∧ ThreeSetCondition G t)) := by
    intro n t hn ht G mode
    constructor
    · intro hBA
      have h2t : 2 * t < n := by
        by_contra hle
        exact ba_impossible_of_le_two_mul n t ht (by omega) G mode hBA
      refine ⟨h2t, ?_⟩
      intro A B C hAB hAC hBC hAlo hBlo hClo hAhi hBhi hChi hsum
      by_contra hno
      have h1 : ∀ x ∈ C, G.verifiers x ∩ A = ∅ ∨ G.verifiers x ∩ B = ∅ := by
        intro x hx
        by_contra hx'
        push Not at hx'
        exact hno ⟨x, hx, hx'.1, hx'.2⟩
      have hA : A.Nonempty := Finset.card_pos.1 (by omega)
      have hB : B.Nonempty := Finset.card_pos.1 (by omega)
      have hC : C.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨S, hS⟩ := hC
      obtain ⟨P, T, hP⟩ := bb_of_ba n t G mode hBA S
      refine broadcast_obstruction n t hn ht G A B C hA hB ⟨S, hS⟩ hAB hAC hBC hAlo hBlo hClo
        hAhi hBhi hChi hsum S hS h1 mode ⟨P, ?_⟩
      intro vk hvk c F hF session κ henc tr hrun
      obtain ⟨h1, h2, h3⟩ := hP vk hvk c F hF session κ henc tr hrun
      exact ⟨fun j hj => ⟨T, h1 j hj⟩, h2, h3⟩
    · rintro ⟨h2t, hG⟩
      exact ⟨Gen.PiBA mm, 5 * (t + 1), Gen.solvesBA_of_matchBound mm hmm n t hn h2t G hG mode⟩
  refine ⟨fun n t hn ht G mode => ⟨key n t hn ht G mode, fun h => ?_, fun h hBA => ?_⟩, ?_⟩
  · rw [key n t hn ht G mode, ← ShiAuth_threeSet_iff_complete n t hn h G]
    exact ⟨fun h' => h'.2, fun h' => ⟨by omega, h'⟩⟩
  · exact ba_impossible_of_le_two_mul n t ht h G mode hBA
  · exact ⟨Gen.PiBA mm, hpoly, ShiAuth_exactRounds mm,
      fun n t hn _ G h2t hG => Gen.solvesBA_of_matchBound mm hmm n t hn h2t G hG .localTables⟩

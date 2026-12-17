-- Prove2me | solution 1 for Farhat2026.discard_lemma
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:32:40.425721+00:00
-- url     : https://prove2.me/submissions/62a61ef1-e52f-4888-9553-5ec6cf607eb8

import Mathlib
import Definitions.hex_24.hex_b8.Def_Farhat2026_Defs
set_option autoImplicit false

set_option autoImplicit false

open Finset

namespace Farhat2026

theorem sum_card_eq {M N : Type*} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (A : N → Finset M) : ∑ a, (A a).card = ∑ g, recipients A g := by
  unfold recipients
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [← Finset.sum_filter]; congr 1; ext g; simp

theorem sum_weighted_eq {M N : Type*} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (A : N → Finset M) (h : M → ℕ) :
    ∑ a, ∑ g ∈ A a, h g = ∑ g, recipients A g * h g := by
  unfold recipients
  have e : ∀ a, ∑ g ∈ A a, h g = ∑ g, if g ∈ A a then h g else 0 := by
    intro a; rw [← Finset.sum_filter]; congr 1; ext g; simp
  simp only [e]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro g _
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

theorem occ_le {M N : Type*} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (A : N → Finset M) : ∑ a, (A a).card ≤ Fintype.card M + copyCost A := by
  rw [sum_card_eq]; unfold copyCost
  rw [← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun g _ => by omega)

theorem label_le {M N : Type*} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (A : N → Finset M) (ℓ : M → ℕ) (hℓ : ∀ g, ℓ g ≤ 16) :
    ∑ a, ∑ g ∈ A a, ℓ g ≤ ∑ g, ℓ g + 16 * copyCost A := by
  rw [sum_weighted_eq]; unfold copyCost
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro g _
  rcases Nat.eq_zero_or_pos (recipients A g) with h0 | hpos
  · rw [h0]; simp
  · obtain ⟨k, hk⟩ : ∃ k, recipients A g = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hk, Nat.add_sub_cancel]
    have := hℓ g
    nlinarith

theorem holders_late_le {M N : Type*} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    [LinearOrder N] (A : N → Finset M) (g : M) :
    (univ.filter (fun a => g ∈ A a ∧ ∃ b, g ∈ A b ∧ b < a)).card ≤ recipients A g - 1 := by
  unfold recipients
  set H := univ.filter (fun a => g ∈ A a) with hH
  rcases H.eq_empty_or_nonempty with he | hne
  · have : univ.filter (fun a => g ∈ A a ∧ ∃ b, g ∈ A b ∧ b < a) = ∅ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro ha
      have : a ∈ H := by rw [hH]; simp [ha]
      rw [he] at this; simp at this
    rw [this]; simp
  · rw [← Finset.card_erase_of_mem (Finset.min'_mem H hne)]
    apply Finset.card_le_card
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨ha1, b, hb, hba⟩ := ha
    rw [Finset.mem_erase]
    have hbH : b ∈ H := by rw [hH]; simp [hb]
    have haH : a ∈ H := by rw [hH]; simp [ha1]
    refine ⟨?_, haH⟩
    intro hm
    have := Finset.min'_le H b hbH
    rw [← hm] at this
    exact absurd hba (not_lt.mpr this)

/-- Lemma 3 (discard): with at most `c` extra copies, at least `n - 37c` bundles can be kept as
pairwise disjoint triples of label sum 19. -/
theorem discard_lemma_arch {M : Type*} [Fintype M] [DecidableEq M] (n c : ℕ)
    (A : Fin n → Finset M) (ℓ : M → ℕ) (hM : Fintype.card M = 3 * n) (hℓ : ∀ g, ℓ g ≤ 16)
    (hsum : ∑ g, ℓ g = 19 * n) (hcost : copyCost A ≤ c) (h3 : ∀ a, 3 ≤ (A a).card)
    (h19 : ∀ a, (A a).card = 3 → 19 ≤ ∑ g ∈ A a, ℓ g) :
    ∃ R : Finset (Fin n), n ≤ R.card + 37 * c ∧
      (∀ a ∈ R, (A a).card = 3 ∧ ∑ g ∈ A a, ℓ g = 19) ∧
      ∀ a ∈ R, ∀ b ∈ R, a ≠ b → Disjoint (A a) (A b) := by
  set T := univ.filter (fun a : Fin n => (A a).card = 3) with hT
  set G := T.filter (fun a => ∑ g ∈ A a, ℓ g = 19) with hG
  set B := T.filter (fun a => ¬ ∑ g ∈ A a, ℓ g = 19) with hB
  set R := G.filter (fun a => ∀ g ∈ A a, ∀ b, g ∈ A b → a ≤ b) with hR
  -- (1) at most c bundles are not triples
  have hTc : (univ.filter (fun a : Fin n => ¬ (A a).card = 3)).card + T.card = n := by
    rw [add_comm, hT, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fin]
  have hocc := occ_le A
  have hsplit := Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin n))
    (fun a => (A a).card = 3) (fun a => (A a).card)
  have hT3 : ∑ a ∈ T, (A a).card = 3 * T.card := by
    rw [Finset.sum_congr rfl (fun a ha => (Finset.mem_filter.mp ha).2), Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hN4 : 4 * (univ.filter (fun a : Fin n => ¬ (A a).card = 3)).card ≤
      ∑ a ∈ univ.filter (fun a : Fin n => ¬ (A a).card = 3), (A a).card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum; intro a ha
    have := (Finset.mem_filter.mp ha).2; have := h3 a; omega
  have h1 : n ≤ T.card + c := by
    rw [← hT] at hsplit; omega
  -- (2) at most 35c triples have label sum above 19
  have hGB : G.card + B.card = T.card := Finset.card_filter_add_card_filter_not _
  have hlab := label_le A ℓ hℓ
  have hsub : ∑ a ∈ T, ∑ g ∈ A a, ℓ g ≤ ∑ a, ∑ g ∈ A a, ℓ g :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hsplitT := Finset.sum_filter_add_sum_filter_not T
    (fun a => ∑ g ∈ A a, ℓ g = 19) (fun a => ∑ g ∈ A a, ℓ g)
  have hG19 : ∑ a ∈ G, ∑ g ∈ A a, ℓ g = 19 * G.card := by
    rw [Finset.sum_congr rfl (fun a ha => (Finset.mem_filter.mp ha).2), Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hB20 : 20 * B.card ≤ ∑ a ∈ B, ∑ g ∈ A a, ℓ g := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum; intro a ha
    have hb := Finset.mem_filter.mp ha
    have hta := (Finset.mem_filter.mp hb.1).2
    have := h19 a hta; have := hb.2; omega
  have h2 : 19 * G.card + 20 * B.card ≤ 19 * n + 16 * c := by
    rw [← hG, ← hB] at hsplitT; omega
  -- (3) keeping only the first holder of each good loses at most c triples
  have hRG : G.card = R.card + (G.filter (fun a => ¬ ∀ g ∈ A a, ∀ b, g ∈ A b → a ≤ b)).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hlate : (G.filter (fun a => ¬ ∀ g ∈ A a, ∀ b, g ∈ A b → a ≤ b)).card ≤ copyCost A := by
    calc (G.filter (fun a => ¬ ∀ g ∈ A a, ∀ b, g ∈ A b → a ≤ b)).card
        ≤ (univ.biUnion (fun g => univ.filter
            (fun a => g ∈ A a ∧ ∃ b, g ∈ A b ∧ b < a))).card := by
          apply Finset.card_le_card
          intro a ha
          have hna := (Finset.mem_filter.mp ha).2
          push Not at hna
          obtain ⟨g, hg, b, hb, hba⟩ := hna
          rw [Finset.mem_biUnion]
          refine ⟨g, mem_univ g, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hg, b, hb, hba⟩
      _ ≤ ∑ g, (univ.filter (fun a => g ∈ A a ∧ ∃ b, g ∈ A b ∧ b < a)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ g, (recipients A g - 1) := Finset.sum_le_sum (fun g _ => by convert holders_late_le A g; rfl)
      _ = copyCost A := rfl
  refine ⟨R, by omega, ?_, ?_⟩
  · intro a ha
    have haG := (Finset.mem_filter.mp ha).1
    have haT := (Finset.mem_filter.mp haG).1
    exact ⟨(Finset.mem_filter.mp haT).2, (Finset.mem_filter.mp haG).2⟩
  · intro a ha b hb hab
    rw [Finset.disjoint_left]
    intro g hga hgb
    have h1' := (Finset.mem_filter.mp ha).2 g hga b hgb
    have h2' := (Finset.mem_filter.mp hb).2 g hgb a hga
    exact hab (le_antisymm h1' h2')

end Farhat2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Farhat2026 in
theorem solution {M : Type*} [Fintype M] [DecidableEq M] (n c : ℕ)
    (A : Fin n → Finset M) (ℓ : M → ℕ) (hM : Fintype.card M = 3 * n) (hℓ : ∀ g, ℓ g ≤ 16)
    (hsum : ∑ g, ℓ g = 19 * n) (hcost : copyCost A ≤ c) (h3 : ∀ a, 3 ≤ (A a).card)
    (h19 : ∀ a, (A a).card = 3 → 19 ≤ ∑ g ∈ A a, ℓ g) :
    ∃ R : Finset (Fin n), n ≤ R.card + 37 * c ∧
      (∀ a ∈ R, (A a).card = 3 ∧ ∑ g ∈ A a, ℓ g = 19) ∧
      ∀ a ∈ R, ∀ b ∈ R, a ≠ b → Disjoint (A a) (A b) := by
  apply Farhat2026.discard_lemma_arch <;> assumption

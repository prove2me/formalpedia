-- Prove2me | solution 1 for RoundOptVSS.lemma_A_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T22:50:52.264361+00:00
-- url     : https://prove2.me/submissions/bf24967e-30a8-4821-8a49-d2b0fc703e5d

import Mathlib
import Definitions.hex_ae.hex_ee.Def_RoundOptVSS_PackedIC

section
open scoped Polynomial
open Polynomial Classical

namespace RoundOptVSS.Dev.A5

variable {𝔽 𝔼 : Type} [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]

theorem check_plus (I : ICParams 𝔽) (P : 𝔼[X]) (hP : P.natDegree ≤ I.δ) (cp : 𝔽 × 𝔼[X])
    (hcp : CpValid I cp) {α : 𝔽} (hα : α ∈ I.A) :
    Check I (val I P) P cp (some (keyPlus α P)) := by
  have hv : KeyValid I (keyPlus α P : ICKey 𝔼) := ⟨α, hα, rfl⟩
  refine ⟨⟨_, rfl, hv⟩, ⟨hP, rfl⟩, hcp, Or.inl ?_⟩
  have hn : norm I (some (keyPlus α P : ICKey 𝔼)) = keyPlus α P := by
    unfold norm; exact if_pos hv
  rw [hn]; rfl

theorem not_check_minus (I : ICParams 𝔽) (P : 𝔼[X]) (cp : 𝔽 × 𝔼[X]) {α : 𝔽} (hα : α ∈ I.A) :
    ¬ Check I (val I P) P cp (some (keyMinus α P cp)) := by
  have hv : KeyValid I (keyMinus α P cp : ICKey 𝔼) := ⟨α, hα, rfl⟩
  have hn : norm I (some (keyMinus α P cp : ICKey 𝔼)) = keyMinus α P cp := by
    unfold norm; exact if_pos hv
  rintro ⟨-, -, -, h | h⟩ <;> rw [hn] at h <;> simp [keyMinus] at h

theorem vote_eq (I : ICParams 𝔽) {n : ℕ} (P : 𝔼[X]) (hP : P.natDegree ≤ I.δ) (cp : 𝔽 × 𝔼[X])
    (hcp : CpValid I cp) (Z : Finset (Fin n)) (c : Fin n → Option (ICKey 𝔼)) {α : 𝔽}
    (hα : α ∈ I.A) (S : Finset (Fin n)) (hS : S ⊆ Z) :
    voteCount I (val I P) P cp (fun w => if w ∈ Z then (if w ∈ S then some (keyPlus α P)
        else some (keyMinus α P cp)) else c w) =
      (Finset.univ.filter fun w => w ∉ Z ∧ Check I (val I P) P cp (c w)).card + S.card := by
  unfold voteCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hw : w ∈ Z
    · by_cases hs : w ∈ S
      · simp [hw, hs, check_plus I P hP cp hcp hα]
      · simp [hw, hs, not_check_minus I P cp hα]
    · have : w ∉ S := fun h => hw (hS h)
      simp [hw, this]
  · rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
    exact h1.1 (hS h2)

end RoundOptVSS.Dev.A5

namespace RoundOptVSS

open Dev.A5 in
theorem chk_lemma_A_5 {𝔽 𝔼 : Type} [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]
    (I : ICParams 𝔽) (hI : I.Standing) {n : ℕ} (P : 𝔼[X]) (hP : P.natDegree ≤ I.δ)
    (cp : 𝔽 × 𝔼[X]) (hcp : CpValid I cp) (Z : Finset (Fin n))
    (c : Fin n → Option (ICKey 𝔼)) :
    let h0 := (Finset.univ.filter fun w => w ∉ Z ∧ Check I (val I P) P cp (c w)).card
    let K : Set (Fin n → Option (ICKey 𝔼)) := {k | ∀ w, w ∉ Z → k w = c w}
    let wit : 𝔽 → Finset (Fin n) → Fin n → Option (ICKey 𝔼) := fun α S w =>
      if w ∈ Z then (if w ∈ S then some (keyPlus α P) else some (keyMinus α P cp)) else c w
    ((∃ k ∈ K, earlyOpen I (val I P) P cp k = some (val I P)) ↔ I.t + 1 ≤ h0 + Z.card) ∧
    ((∃ k ∈ K, earlyOpen I (val I P) P cp k = none) ↔ h0 ≤ I.t) ∧
    (∀ α ∈ I.A, ∀ S ⊆ Z, I.t + 1 ≤ h0 + S.card →
      wit α S ∈ K ∧ earlyOpen I (val I P) P cp (wit α S) = some (val I P)) ∧
    (∀ α ∈ I.A, h0 ≤ I.t → wit α ∅ ∈ K ∧ earlyOpen I (val I P) P cp (wit α ∅) = none) := by
  intro h0 K wit
  have hα0 := hI.α0_mem
  have hK : ∀ α S, wit α S ∈ K := by
    intro α S w hw; simp [wit, hw]
  have hW : ∀ α ∈ I.A, ∀ S ⊆ Z, voteCount I (val I P) P cp (wit α S) = h0 + S.card :=
    fun α hα S hS => vote_eq I P hP cp hcp Z c hα S hS
  have hUB : ∀ k ∈ K, voteCount I (val I P) P cp k ≤ h0 + Z.card := by
    intro k hk
    unfold voteCount
    calc _ ≤ ((Finset.univ.filter fun w => w ∉ Z ∧ Check I (val I P) P cp (c w)) ∪ Z).card := by
          apply Finset.card_le_card
          intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hw ⊢
          by_cases hz : w ∈ Z
          · exact Or.inr hz
          · left; refine ⟨hz, ?_⟩; rwa [← hk w hz]
      _ ≤ _ := Finset.card_union_le _ _
  have e1 : ∀ k : Fin n → Option (ICKey 𝔼), earlyOpen I (val I P) P cp k = some (val I P) ↔
      I.t + 1 ≤ voteCount I (val I P) P cp k := by
    intro k; unfold earlyOpen; split_ifs with h <;> simp [h]
  have e2 : ∀ k : Fin n → Option (ICKey 𝔼), earlyOpen I (val I P) P cp k = none ↔
      ¬ I.t + 1 ≤ voteCount I (val I P) P cp k := by
    intro k; unfold earlyOpen; split_ifs with h <;> simp [h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨k, hk, h⟩
      exact (e1 k).1 h |>.trans (hUB k hk)
    · intro h
      refine ⟨wit I.α0 Z, hK _ _, (e1 _).2 ?_⟩
      rw [hW _ hα0 Z subset_rfl]; exact h
  · constructor
    · rintro ⟨k, hk, h⟩
      have := (e2 k).1 h
      have h2 : h0 ≤ voteCount I (val I P) P cp k := by
        unfold voteCount
        apply Finset.card_le_card
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rw [hk w hw.1]; exact hw.2
      omega
    · intro h
      refine ⟨wit I.α0 ∅, hK _ _, (e2 _).2 ?_⟩
      rw [hW _ hα0 ∅ (Finset.empty_subset _)]; simp; omega
  · intro α hα S hS h
    refine ⟨hK _ _, (e1 _).2 ?_⟩
    rw [hW α hα S hS]; exact h
  · intro α hα h
    refine ⟨hK _ _, (e2 _).2 ?_⟩
    rw [hW α hα ∅ (Finset.empty_subset _)]; simp; omega

end RoundOptVSS
end

theorem solution : type_of% @RoundOptVSS.chk_lemma_A_5 := @RoundOptVSS.chk_lemma_A_5

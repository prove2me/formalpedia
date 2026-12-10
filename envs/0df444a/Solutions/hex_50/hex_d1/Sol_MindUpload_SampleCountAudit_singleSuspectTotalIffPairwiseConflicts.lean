-- Prove2me | solution 1 for MindUpload.SampleCountAudit.singleSuspectTotalIffPairwiseConflicts
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-10T07:18:29.139568+00:00
-- url     : https://prove2.me/submissions/3453ee1e-87a0-4e7f-8c4a-765254e2f3c4

import Mathlib.Data.Rat.Floor
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

theorem solution
    (m : ℕ) (t : Fin (m+1) → ℚ) (c : Fin (m+1) → ℤ) (r : ℚ)
    (ht : t 0 = 0) (hc : c 0 = 0) :
    (∃ s : Fin (m+1), ∃ p : ℚ, 0 ≤ p ∧ p < 1 ∧
      ∀ i : Fin (m+1), (i = 0 ∨ i ≠ s) → ⌊r*t i+p⌋ = c i) ↔
    (∃ s : Fin (m+1), ∀ i j : Fin (m+1),
      (i = 0 ∨ i ≠ s) → (j = 0 ∨ j ≠ s) →
      (c i : ℚ)-(c j : ℚ) < 1+r*(t i-t j)) := by
  constructor
  · rintro ⟨s, p, -, -, hp⟩
    refine ⟨s, ?_⟩
    intro i j hi hj
    have hfi := hp i hi
    have hfj := hp j hj
    have h1 : (c i : ℚ) ≤ r * t i + p := by
      have h := Int.floor_le (r * t i + p)
      rw [hfi] at h
      exact h
    have h2 : r * t j + p < (c j : ℚ) + 1 := by
      have h := Int.lt_floor_add_one (r * t j + p)
      rw [hfj] at h
      exact h
    have h3 : (c i : ℚ) - (c j : ℚ) < 1 + r * (t i - t j) := by linarith
    exact h3
  · rintro ⟨s, hpair⟩
    -- Allowed index set A, always containing 0.
    set A : Finset (Fin (m+1)) :=
      Finset.univ.filter (fun i : Fin (m+1) => i = 0 ∨ i ≠ s) with hAdef
    have h0A : (0 : Fin (m+1)) ∈ A := by
      simp [hAdef]
    have hmem : ∀ i : Fin (m+1), i ∈ A ↔ (i = 0 ∨ i ≠ s) := by
      intro i
      simp [hAdef]
    have hAne : A.Nonempty := ⟨0, h0A⟩
    -- Lower bound L and upper bound U over A.
    set L : ℚ := (A.image (fun i => (c i : ℚ) - r * t i)).max'
      (Finset.Nonempty.image hAne _) with hLdef
    set U : ℚ := (A.image (fun j => (c j : ℚ) + 1 - r * t j)).min'
      (Finset.Nonempty.image hAne _) with hUdef
    have hf_le : ∀ i ∈ A, (c i : ℚ) - r * t i ≤ L := by
      intro i hi
      apply Finset.le_max'
      simp only [Finset.mem_image]
      exact ⟨i, hi, rfl⟩
    have hU_le : ∀ j ∈ A, U ≤ (c j : ℚ) + 1 - r * t j := by
      intro j hj
      apply Finset.min'_le
      simp only [Finset.mem_image]
      exact ⟨j, hj, rfl⟩
    obtain ⟨i0, hi0A, hi0eq⟩ :
        ∃ i ∈ A, (c i : ℚ) - r * t i = L := by
      have hmemL : L ∈ A.image (fun i => (c i : ℚ) - r * t i) :=
        Finset.max'_mem _ _
      rw [Finset.mem_image] at hmemL
      obtain ⟨i, hi, hieq⟩ := hmemL
      exact ⟨i, hi, hieq⟩
    obtain ⟨j0, hj0A, hj0eq⟩ :
        ∃ j ∈ A, (c j : ℚ) + 1 - r * t j = U := by
      have hmemU : U ∈ A.image (fun j => (c j : ℚ) + 1 - r * t j) :=
        Finset.min'_mem _ _
      rw [Finset.mem_image] at hmemU
      obtain ⟨j, hj, hjeq⟩ := hmemU
      exact ⟨j, hj, hjeq⟩
    have hLU : L < U := by
      have h := hpair i0 j0 ((hmem i0).mp hi0A) ((hmem j0).mp hj0A)
      rw [← hi0eq, ← hj0eq] at *
      linarith
    refine ⟨s, L, ?_, ?_, ?_⟩
    · have h0le := hf_le 0 h0A
      simp [ht, hc] at h0le
      exact h0le
    · have hU0 := hU_le 0 h0A
      simp [ht, hc] at hU0
      linarith
    · intro i hi
      have hiA : i ∈ A := (hmem i).mpr hi
      rw [Int.floor_eq_iff]
      constructor
      · have h := hf_le i hiA
        linarith
      · have h1 : L < U := hLU
        have h2 := hU_le i hiA
        linarith

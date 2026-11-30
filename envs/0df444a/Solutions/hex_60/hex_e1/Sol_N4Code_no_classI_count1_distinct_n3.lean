-- Prove2me | solution 1 for N4Code.no_classI_count1_distinct_n3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:38.736569+00:00
-- url     : https://prove2.me/submissions/24a24ee7-7d43-4a66-86ab-9e711ffaf4f5

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution :
    ∀ C : Code 3, DistinctRows C → ClassI C → count C 1 = 1 → False := by
  intro C hdist h h1
  rcases h with ⟨_, hpar, htot⟩
  have hsum : count C 1 + count C 3 + count C 5 + count C 6 = 3 := by
    unfold totalCounts at htot
    simpa [Finset.sum_insert, Finset.sum_singleton, add_assoc] using htot
  have h2 : count C 3 + count C 5 + count C 6 = 2 := by omega
  have hall_even : Even (count C 3) ∧ Even (count C 5) ∧ Even (count C 6) := by
    rcases hpar with he | ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
    · exact he
    · omega
  rcases hall_even with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
  have hf_le : ∀ u : Fin 3,
      (if colVal (C u) = 1 then 1 else 0) + (if colVal (C u) = 3 then 1 else 0) +
      (if colVal (C u) = 5 then 1 else 0) + (if colVal (C u) = 6 then 1 else 0) ≤ 1 := by
    intro u
    split_ifs <;> omega
  have hfin3 : ∀ f : Fin 3 → ℕ, (∑ t : Fin 3, f t) = f 0 + (f 1 + f 2) := by
    intro f
    have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hsum3 :
      ((if colVal (C 0) = 1 then 1 else 0) + (if colVal (C 0) = 3 then 1 else 0) +
       (if colVal (C 0) = 5 then 1 else 0) + (if colVal (C 0) = 6 then 1 else 0)) +
      ((if colVal (C 1) = 1 then 1 else 0) + (if colVal (C 1) = 3 then 1 else 0) +
       (if colVal (C 1) = 5 then 1 else 0) + (if colVal (C 1) = 6 then 1 else 0)) +
      ((if colVal (C 2) = 1 then 1 else 0) + (if colVal (C 2) = 3 then 1 else 0) +
       (if colVal (C 2) = 5 then 1 else 0) + (if colVal (C 2) = 6 then 1 else 0)) = 3 := by
    have hc1 : count C 1 = (if colVal (C 0) = 1 then 1 else 0) +
        ((if colVal (C 1) = 1 then 1 else 0) + (if colVal (C 2) = 1 then 1 else 0)) := hfin3 _
    have hc3 : count C 3 = (if colVal (C 0) = 3 then 1 else 0) +
        ((if colVal (C 1) = 3 then 1 else 0) + (if colVal (C 2) = 3 then 1 else 0)) := hfin3 _
    have hc5 : count C 5 = (if colVal (C 0) = 5 then 1 else 0) +
        ((if colVal (C 1) = 5 then 1 else 0) + (if colVal (C 2) = 5 then 1 else 0)) := hfin3 _
    have hc6 : count C 6 = (if colVal (C 0) = 6 then 1 else 0) +
        ((if colVal (C 1) = 6 then 1 else 0) + (if colVal (C 2) = 6 then 1 else 0)) := hfin3 _
    omega
  have htypes : ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6 := by
    have h0 := hf_le 0
    have h1' := hf_le 1
    have h2' := hf_le 2
    intro t
    fin_cases t
    · have hval : (if colVal (C 0) = 1 then 1 else 0) + (if colVal (C 0) = 3 then 1 else 0) +
          (if colVal (C 0) = 5 then 1 else 0) + (if colVal (C 0) = 6 then 1 else 0) = 1 := by omega
      by_contra ht
      have hn1 : colVal (C 0) ≠ 1 := fun h => ht (Or.inl h)
      have hn3 : colVal (C 0) ≠ 3 := fun h => ht (Or.inr (Or.inl h))
      have hn5 : colVal (C 0) ≠ 5 := fun h => ht (Or.inr (Or.inr (Or.inl h)))
      have hn6 : colVal (C 0) ≠ 6 := fun h => ht (Or.inr (Or.inr (Or.inr h)))
      simp [hn1, hn3, hn5, hn6] at hval
    · have hval : (if colVal (C 1) = 1 then 1 else 0) + (if colVal (C 1) = 3 then 1 else 0) +
          (if colVal (C 1) = 5 then 1 else 0) + (if colVal (C 1) = 6 then 1 else 0) = 1 := by omega
      by_contra ht
      have hn1 : colVal (C 1) ≠ 1 := fun h => ht (Or.inl h)
      have hn3 : colVal (C 1) ≠ 3 := fun h => ht (Or.inr (Or.inl h))
      have hn5 : colVal (C 1) ≠ 5 := fun h => ht (Or.inr (Or.inr (Or.inl h)))
      have hn6 : colVal (C 1) ≠ 6 := fun h => ht (Or.inr (Or.inr (Or.inr h)))
      simp [hn1, hn3, hn5, hn6] at hval
    · have hval : (if colVal (C 2) = 1 then 1 else 0) + (if colVal (C 2) = 3 then 1 else 0) +
          (if colVal (C 2) = 5 then 1 else 0) + (if colVal (C 2) = 6 then 1 else 0) = 1 := by omega
      by_contra ht
      have hn1 : colVal (C 2) ≠ 1 := fun h => ht (Or.inl h)
      have hn3 : colVal (C 2) ≠ 3 := fun h => ht (Or.inr (Or.inl h))
      have hn5 : colVal (C 2) ≠ 5 := fun h => ht (Or.inr (Or.inr (Or.inl h)))
      have hn6 : colVal (C 2) ≠ 6 := fun h => ht (Or.inr (Or.inr (Or.inr h)))
      simp [hn1, hn3, hn5, hn6] at hval
  have hzero : ∀ k, count C k = 0 → ∀ t : Fin 3, colVal (C t) ≠ k := by
    intro k hk t hkt
    have hck : count C k = (if colVal (C 0) = k then 1 else 0) +
        ((if colVal (C 1) = k then 1 else 0) + (if colVal (C 2) = k then 1 else 0)) := hfin3 _
    fin_cases t
    · have h0 : colVal (C 0) = k := hkt
      simp [h0] at hck
      omega
    · have h1'' : colVal (C 1) = k := hkt
      simp [h1''] at hck
      omega
    · have h2'' : colVal (C 2) = k := hkt
      simp [h2''] at hck
      omega
  have h101 : ∀ col : Column, colVal col = 1 → col 0 = col 1 := by decide
  have h301 : ∀ col : Column, colVal col = 3 → col 0 = col 1 := by decide
  have h102 : ∀ col : Column, colVal col = 1 → col 0 = col 2 := by decide
  have h502 : ∀ col : Column, colVal col = 5 → col 0 = col 2 := by decide
  have h112 : ∀ col : Column, colVal col = 1 → col 1 = col 2 := by decide
  have h612 : ∀ col : Column, colVal col = 6 → col 1 = col 2 := by decide
  have hcase : (count C 5 = 0 ∧ count C 6 = 0) ∨ (count C 3 = 0 ∧ count C 6 = 0) ∨ (count C 3 = 0 ∧ count C 5 = 0) := by
    omega
  rcases hcase with ⟨hc5, hc6⟩ | ⟨hc3, hc6⟩ | ⟨hc3, hc5⟩
  · apply hdist 0 1 (by decide)
    funext t
    rcases htypes t with ht | ht | ht | ht
    · exact h101 (C t) ht
    · exact h301 (C t) ht
    · exact absurd ht (hzero 5 hc5 t)
    · exact absurd ht (hzero 6 hc6 t)
  · apply hdist 0 2 (by decide)
    funext t
    rcases htypes t with ht | ht | ht | ht
    · exact h102 (C t) ht
    · exact absurd ht (hzero 3 hc3 t)
    · exact h502 (C t) ht
    · exact absurd ht (hzero 6 hc6 t)
  · apply hdist 1 2 (by decide)
    funext t
    rcases htypes t with ht | ht | ht | ht
    · exact h112 (C t) ht
    · exact absurd ht (hzero 3 hc3 t)
    · exact absurd ht (hzero 5 hc5 t)
    · exact h612 (C t) ht
end N4Code

-- Prove2me | solution 1 for DynApproxIdx.Main.IndexGeometry.maxLen_le_three_scale
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T23:55:07.295562+00:00
-- url     : https://prove2.me/submissions/c17d2152-44a7-4ea9-97a8-bdff61eaf94e

import Definitions.hex_a4.hex_58.Def_DynApproxIdx_Main_RestrictedIndex
import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index
import Theorems.hex_d6.hex_76.Thm_DynApproxIdx_Main_IndexGeometry_text_length_le_three_scale

open DynApproxIdx.Main

/-- The longest text of a restricted sequence is at most `3 * s`. -/
theorem solution (k s : ℕ) (σ : List Op) (hσ : RestrictedSeq k s σ) :
    maxLen k σ ≤ 3 * s := by
  have hs : 2 ^ k ≤ s := hσ.2.1
  have hseed : 2 ^ k ≤ 3 * s := by omega
  have hbound : ∀ j ∈ List.range (σ.length + 1), (textAt σ j).length ≤ 3 * s := by
    intro j hj
    simp only [List.mem_range] at hj
    exact DynApproxIdx.Main.IndexGeometry.text_length_le_three_scale k s σ hσ j (by omega)
  have hfold : ∀ (l : List ℕ) (a b : ℕ), a ≤ b → (∀ x ∈ l, x ≤ b) → l.foldl max a ≤ b := by
    intro l
    induction l with
    | nil => intro a b ha _; simpa using ha
    | cons x xs ih =>
        intro a b ha h
        exact ih (max a x) b (max_le ha (h x (by simp))) (fun y hy => h y (by simp [hy]))
  have := hfold ((List.range (σ.length + 1)).map (fun j => (textAt σ j).length)) (2 ^ k) (3 * s)
    hseed
    (by
      intro x hx
      simp only [List.mem_map] at hx
      rcases hx with ⟨j, hj, rfl⟩
      exact hbound j hj)
  simpa only [maxLen] using this

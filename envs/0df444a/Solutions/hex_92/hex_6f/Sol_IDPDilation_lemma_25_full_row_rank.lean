-- Prove2me | solution 1 for IDPDilation.lemma_25_full_row_rank
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:52:20.691479+00:00
-- url     : https://prove2.me/submissions/6954ee65-35b8-4273-8086-f9b41dd02f09

import Mathlib

theorem solution (m Δ : ℕ) (hΔ : 1 ≤ Δ) :
    Submodule.span ℝ (Set.range (fun κ : Fin m → Fin (2 * Δ + 1) =>
      (Fin.cons (1 : ℝ) (fun i => ((κ i : ℕ) : ℝ) - (Δ : ℝ)) : Fin (m + 1) → ℝ))) = ⊤ ∧
    Fintype.card (Fin m → Fin (2 * Δ + 1)) = (2 * Δ + 1) ^ m := by
  classical
  refine ⟨?_, by simp⟩
  set colR : (Fin m → Fin (2 * Δ + 1)) → Fin (m + 1) → ℝ := fun κ =>
    (Fin.cons (1 : ℝ) (fun i => ((κ i : ℕ) : ℝ) - (Δ : ℝ)) : Fin (m + 1) → ℝ) with hcol
  let κ0 : Fin m → Fin (2 * Δ + 1) := fun _ => ⟨Δ, by omega⟩
  let κi : Fin m → Fin m → Fin (2 * Δ + 1) := fun i j =>
    if j = i then ⟨Δ + 1, by omega⟩ else ⟨Δ, by omega⟩
  have h0 : colR κ0 = Pi.single 0 1 := by
    funext r
    refine Fin.cases ?_ (fun r => ?_) r
    · simp [hcol]
    · simp [hcol, κ0]
  have hi : ∀ i, colR (κi i) - colR κ0 = Pi.single i.succ 1 := by
    intro i; funext r
    refine Fin.cases ?_ (fun r => ?_) r
    · simp [hcol]
    · by_cases h : r = i
      · subst h; simp [hcol, κ0, κi]
      · simp [hcol, κ0, κi, h, Fin.succ_inj]
  have hs : ∀ j : Fin (m + 1), (Pi.single j (1 : ℝ) : Fin (m + 1) → ℝ) ∈
      Submodule.span ℝ (Set.range colR) := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [← h0]; exact Submodule.subset_span ⟨κ0, rfl⟩
    · rw [← hi i]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨κi i, rfl⟩)
        (Submodule.subset_span ⟨κ0, rfl⟩)
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ j, v j • (Pi.single j (1 : ℝ) : Fin (m + 1) → ℝ) := by
    funext r; simp [Pi.single_apply]
  rw [hv]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hs j)

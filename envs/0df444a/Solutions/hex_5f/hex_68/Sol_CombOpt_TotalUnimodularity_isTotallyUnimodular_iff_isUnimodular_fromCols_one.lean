-- Prove2me | solution 1 for CombOpt.TotalUnimodularity.isTotallyUnimodular_iff_isUnimodular_fromCols_one
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T12:46:45.665355+00:00
-- url     : https://prove2.me/submissions/a0379c2a-ce5b-4bc4-9049-747f72da111a

import Mathlib
import Definitions.hex_97.hex_c7.Def_CombOpt_TotalUnimodularity_IsUnimodular

/-!
Informal proof. Write `B = [A I]`.
(→) `B` is totally unimodular (Mathlib `fromCols_one_isTotallyUnimodular_iff`), so every
`m × m` column submatrix has determinant in `{0, ±1}`. Its rank over `ℝ` is `m`: at most the
number of rows, and at least `rank (B * [0; I]) = rank I = m`.
(←) Take a `k × k` submatrix `A[f, g]` with `f, g` injective. Let `R` be the rows outside the
range of `f`. Index the rows of `B` as `Fin k ⊕ R` (via `f` and the inclusion of `R`) and pick
the columns `inl (g j)` for `j : Fin k` and `inr r` for `r : R`. In this order the chosen
`m × m` submatrix of `B` is the block matrix `[[A[f,g], 0], [*, I]]` (the identity block has
zeros in rows `f j`, as `r ∉ range f`), so its determinant equals `det A[f,g]`; reindexing rows
and columns by the same equivalence leaves the determinant unchanged. The columns are distinct,
so unimodularity gives `det A[f,g] ∈ {0, ±1}`.
-/

open Matrix CombOpt.TotalUnimodularity

theorem solution {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) :
    A.IsTotallyUnimodular ↔
      IsUnimodular (Matrix.fromCols A (1 : Matrix (Fin m) (Fin m) ℤ)) := by
  classical
  constructor
  · intro hA
    have hB := (fromCols_one_isTotallyUnimodular_iff A).mpr hA
    refine ⟨?_, ?_⟩
    · refine le_antisymm ((rank_le_card_height _).trans_eq (Fintype.card_fin m)) ?_
      have hmul : (fromCols A (1 : Matrix (Fin m) (Fin m) ℤ)).map (Int.cast : ℤ → ℝ) *
          fromRows (0 : Matrix (Fin n) (Fin m) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
        rw [show (fromCols A (1 : Matrix (Fin m) (Fin m) ℤ)).map (Int.cast : ℤ → ℝ) =
            fromCols (A.map (Int.cast : ℤ → ℝ)) 1 by
          ext i (j | j) <;> simp [Matrix.one_apply]]
        rw [fromCols_mul_fromRows]
        simp
      calc m = (1 : Matrix (Fin m) (Fin m) ℝ).rank := by simp [rank_one]
        _ ≤ _ := hmul ▸ rank_mul_le_left _ _
    · intro f hf _
      obtain ⟨s, hs⟩ := hB m id f Function.injective_id hf
      rcases s with _ | _ | _
      · simp_all
      · simp at hs
        exact Or.inr hs.symm
      · simp at hs
        exact Or.inl hs.symm
  · rintro ⟨-, hU⟩ k f g hf hg
    let R := {i : Fin m // i ∉ Set.range f}
    let σ : Fin k ⊕ R ≃ Fin m :=
      (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl R)).trans
        (Equiv.sumCompl (· ∈ Set.range f))
    let h' : Fin k ⊕ R → Fin n ⊕ Fin m := Sum.elim (fun j => Sum.inl (g j)) (fun r => Sum.inr r.1)
    have hh' : Function.Injective h' := by
      rintro (a | a) (b | b) hab <;> simp [h'] at hab
      · exact congrArg Sum.inl (hg hab)
      · exact congrArg Sum.inr (Subtype.ext hab)
    let B := fromCols A (1 : Matrix (Fin m) (Fin m) ℤ)
    have hσl : ∀ j, σ (Sum.inl j) = f j := fun j => rfl
    have hσr : ∀ r : R, σ (Sum.inr r) = r.1 := fun r => rfl
    have hblock : (B.submatrix id (h' ∘ σ.symm)).submatrix σ σ =
        fromBlocks (A.submatrix f g) 0 (A.submatrix (fun r : R => r.1) g) 1 := by
      ext (a | a) (b | b)
      · show B (σ (Sum.inl a)) (h' (σ.symm (σ (Sum.inl b)))) = A (f a) (g b)
        rw [Equiv.symm_apply_apply, hσl]
        rfl
      · show B (σ (Sum.inl a)) (h' (σ.symm (σ (Sum.inr b)))) = 0
        rw [Equiv.symm_apply_apply, hσl]
        show (1 : Matrix (Fin m) (Fin m) ℤ) (f a) b.1 = 0
        rw [one_apply_ne]
        intro hab
        exact b.2 ⟨a, hab⟩
      · show B (σ (Sum.inr a)) (h' (σ.symm (σ (Sum.inl b)))) = A a.1 (g b)
        rw [Equiv.symm_apply_apply, hσr]
        rfl
      · show B (σ (Sum.inr a)) (h' (σ.symm (σ (Sum.inr b)))) = (1 : Matrix R R ℤ) a b
        rw [Equiv.symm_apply_apply, hσr]
        show (1 : Matrix (Fin m) (Fin m) ℤ) a.1 b.1 = (1 : Matrix R R ℤ) a b
        by_cases hab : a = b
        · subst hab; simp
        · rw [one_apply_ne (fun h => hab (Subtype.ext h)), one_apply_ne hab]
    have hdet : (B.submatrix id (h' ∘ σ.symm)).det = (A.submatrix f g).det := by
      rw [← det_submatrix_equiv_self σ, hblock, det_fromBlocks_zero₁₂, det_one, mul_one]
    have hinj : Function.Injective (h' ∘ σ.symm) := hh'.comp σ.symm.injective
    by_cases h0 : (A.submatrix f g).det = 0
    · exact ⟨0, by simp [h0]⟩
    · rcases hU _ hinj (hdet ▸ h0) with h1 | h1 <;> rw [hdet] at h1
      · exact ⟨1, by simp [h1]⟩
      · exact ⟨-1, by simp [h1]⟩

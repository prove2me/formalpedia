-- Prove2me | solution 1 for IDPDilation.value_column_permutation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:35:00.475217+00:00
-- url     : https://prove2.me/submissions/ecb69cb0-cfed-421a-a522-03161cf1682f

import Mathlib
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

open FourBlockIP.FPT

theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (f g : SepConvexExt n)
    (σ : Fin n ≃ Fin n) (hg : ∀ j x, g.coord j x = f.coord (σ j) x) (r : Fin m → ℤ) (M : ℕ)
    (z : Fin m → ℤ) :
    valueFn (A.submatrix id σ) g r M z = valueFn A f r M z := by
  unfold valueFn
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ σ.symm, ?_, ?_⟩
    · rw [← hx]; funext i
      simp only [Matrix.submatrix, Function.comp]
      exact (Equiv.sum_comp σ (fun j => A i j * x (σ.symm j))).symm.trans (by simp)
    · unfold SepConvexExt.eval
      simp only [hg, castVec, Function.comp]
      rw [← Equiv.sum_comp σ (fun j => f.coord j ((x (σ.symm j) : ℤ) : ℝ))]
      simp
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ σ, ?_, ?_⟩
    · rw [← hx]; funext i
      simp only [Matrix.submatrix, Function.comp, id]
      exact Equiv.sum_comp σ (fun j => A i j * x j)
    · unfold SepConvexExt.eval
      simp only [hg, castVec, Function.comp]
      exact (Equiv.sum_comp σ (fun j => f.coord j ((x j : ℤ) : ℝ))).symm

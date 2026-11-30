-- Prove2me | solution 1 for TarskiBootstrap.Dimensional.norm_submatrix_equiv
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:59:00.767999+00:00
-- url     : https://prove2.me/submissions/7f023262-c079-4c3b-a8c2-0c7d1e81b37c

import Mathlib

open scoped Matrix

lemma TBB_norm_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (w : ι → ℝ) : ‖(WithLp.toLp 2 (fun a => w (e a)) : EuclideanSpace ℝ κ)‖ =
      ‖(WithLp.toLp 2 w : EuclideanSpace ℝ ι)‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp e (fun i => ‖w i‖ ^ 2)

lemma TBB_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι ι ℝ) (e : κ ≃ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M.submatrix e e)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  set y : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => x (e.symm i))
  have hy : ‖y‖ = ‖x‖ := by
    have := TBB_norm_comp_equiv e (fun i => x (e.symm i))
    simp only [Equiv.symm_apply_apply] at this
    rw [← this]
  have hv : Matrix.toEuclideanCLM (𝕜 := ℝ) (M.submatrix e e) x =
      WithLp.toLp 2 (fun a => (Matrix.toEuclideanCLM (𝕜 := ℝ) M y) (e a)) := by
    ext a
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, y]
    rw [← Equiv.sum_comp e (fun i => M (e a) i * x (e.symm i))]
    simp
  rw [hv]
  have h2 := TBB_norm_comp_equiv e (fun i => (Matrix.toEuclideanCLM (𝕜 := ℝ) M y) i)
  rw [h2, ← hy]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm y

theorem solution {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι ι ℝ) (e : κ ≃ ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M.submatrix e e)‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ := by
  refine le_antisymm (TBB_le M e) ?_
  have h := TBB_le (M.submatrix e e) e.symm
  simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at h
  exact h

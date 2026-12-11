-- Prove2me | solution 1 for GlobalTheory.KJAvg.cptU
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:33:53.138535+00:00
-- url     : https://prove2.me/submissions/c4fee448-d47c-4d17-8c88-611c6221c9c9

import Mathlib
set_option autoImplicit false
theorem solution (m : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin m) ℂ) := by
  have hc : IsCompact (Set.pi Set.univ fun i : Fin m => Set.pi Set.univ fun j : Fin m => Metric.closedBall (0:ℂ) 1) :=
    isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_closedBall _ _
  have hset : (Matrix.unitaryGroup (Fin m) ℂ : Set (Matrix (Fin m) (Fin m) ℂ)) = {U | star U * U = 1 ∧ U * star U = 1} := by
    ext U; exact ⟨fun h => ⟨Matrix.mem_unitaryGroup_iff'.mp h, Matrix.mem_unitaryGroup_iff.mp h⟩, fun h => Matrix.mem_unitaryGroup_iff.mpr h.2⟩
  have hcl : IsClosed (Matrix.unitaryGroup (Fin m) ℂ : Set (Matrix (Fin m) (Fin m) ℂ)) := by
    rw [hset]
    refine IsClosed.inter (isClosed_eq ?_ continuous_const) (isClosed_eq ?_ continuous_const)
    · exact (continuous_id.matrix_conjTranspose).matrix_mul continuous_id
    · exact continuous_id.matrix_mul (continuous_id.matrix_conjTranspose)
  have hsub : (Matrix.unitaryGroup (Fin m) ℂ : Set (Matrix (Fin m) (Fin m) ℂ)) ⊆ Set.pi Set.univ fun i : Fin m => Set.pi Set.univ fun j : Fin m => Metric.closedBall (0:ℂ) 1 := by
    intro U hU i _ j _
    have h1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have h2 := congrFun (congrFun h1 j) j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] at h2
    have h3 : ∑ k, Complex.normSq (U k j) = 1 := by
      have := congrArg Complex.re h2
      simpa [Complex.normSq_apply, Complex.mul_re, mul_comm] using this
    have h4 : Complex.normSq (U i j) ≤ 1 := by
      rw [← h3]
      exact Finset.single_le_sum (f := fun k => Complex.normSq (U k j)) (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_def]
    calc Real.sqrt (Complex.normSq (U i j)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h4
      _ = 1 := Real.sqrt_one
  exact isCompact_iff_compactSpace.mp (hc.of_isClosed_subset hcl hsub)

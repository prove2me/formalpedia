-- Prove2me | solution 1 for FoxmanQFT.fact_A_3
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T07:31:19.027992+00:00
-- url     : https://prove2.me/submissions/df92853b-a40d-4672-baec-6e5251300ba9

import Definitions.hex_f3.hex_f6.Def_SemisimpleQFT_Fourier

open scoped Matrix.Norms.L2Operator

/-- Row-wise Cauchy-Schwarz: `‖∑ⱼ Mᵢⱼ xⱼ‖² ≤ (∑ⱼ ‖Mᵢⱼ‖²) ‖x‖²`. -/
lemma foxmanA3_row_bound {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι)
    (i : ι) : ‖∑ j, M i j * x.ofLp j‖ ^ 2 ≤ (∑ j, ‖M i j‖ ^ 2) * ‖x‖ ^ 2 := by
  have h1 : ‖∑ j, M i j * x.ofLp j‖ ≤ ∑ j, ‖M i j‖ * ‖x.ofLp j‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul]
  calc ‖∑ j, M i j * x.ofLp j‖ ^ 2 ≤ (∑ j, ‖M i j‖ * ‖x.ofLp j‖) ^ 2 := by gcongr
    _ ≤ (∑ j, ‖M i j‖ ^ 2) * ∑ j, ‖x.ofLp j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ j, ‖M i j‖ ^ 2) * ‖x‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (ε : ℝ)
    (hM : ∀ i j : ι, ‖M i j‖ ≤ ε) :
    QAlgorithms.specNorm M ≤ ε * Fintype.card ι := by
  have hC : 0 ≤ ε * Fintype.card ι := by
    rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
    · simp
    · exact mul_nonneg ((norm_nonneg _).trans (hM i i)) (Nat.cast_nonneg _)
  show ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M‖ ≤ _
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  have hTx := ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M) x).norm_sq_eq
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct] at hTx
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  calc ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M) x‖ ^ 2
      = ∑ i, ‖∑ j, M i j * x.ofLp j‖ ^ 2 := hTx
    _ ≤ ∑ i, (∑ j, ‖M i j‖ ^ 2) * ‖x‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => foxmanA3_row_bound M x i
    _ ≤ ∑ _i : ι, (∑ _j : ι, ε ^ 2) * ‖x‖ ^ 2 := by
        gcongr with i _ j _
        exact hM i j
    _ = (ε * Fintype.card ι * ‖x‖) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

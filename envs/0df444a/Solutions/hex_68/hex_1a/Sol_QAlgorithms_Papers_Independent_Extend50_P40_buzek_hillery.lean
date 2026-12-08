-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P40.buzek_hillery
-- status  : ACCEPTED   (prove)
-- author  : @Yivy Yu
-- created : 2026-12-08T02:09:54.177476+00:00
-- url     : https://prove2.me/submissions/fa9d4fb1-6fc2-4279-980b-5e246bd84311

import Definitions.hex_71.hex_06.Def_QAlgorithms_Papers_Independent_Extend50_P40
noncomputable section
namespace QAlgorithms.Papers.Independent.Extend50.P40
open QAlgorithms
open scoped Matrix ComplexConjugate
open QAlgorithms.Papers.Independent.Dependency50.P48 (pureFidelity)
open QAlgorithms.Papers.Independent.Support21.P16 (oneMixed)
namespace BHProof

/-- The two discarded-machine basis states give a normalized Kraus family for any isometry. -/
theorem channel_of_isometry {d : ℕ} (V : Matrix (Triple d) (Fin d) ℂ)
    (hV : Vᴴ * V = 1) : IsChannel (cloneChannel V) := by
  let K : Fin d → Matrix (Fin d × Fin d) (Fin d) ℂ :=
    fun m p i => V (p.1, (p.2, m)) i
  refine ⟨d, K, ?_, ?_⟩
  · unfold IsKrausFamily
    have hk : ∑ m, (K m)ᴴ * K m = Vᴴ * V := by
      ext i j
      rw [Matrix.sum_apply]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      dsimp only [K]
      rw [Finset.sum_comm]
      congr 1
      funext a
      rw [Finset.sum_comm]
    exact hk.trans hV
  intro A
  ext p q
  simp only [cloneChannel, krausApply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, K]
  congr 1

/-- Both nonzero amplitudes are multiples of one real square root. -/
theorem large_eq_twice_small : (Real.sqrt (2/3) : ℂ) = 2 * (Real.sqrt (1/6) : ℂ) := by
  have hr : Real.sqrt (2/3) = 2 * Real.sqrt (1/6) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  exact_mod_cast hr

theorem small_sq : (Real.sqrt (1/6) : ℂ) ^ 2 = (1/6 : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The two columns of the concrete cloner form an orthonormal pair. -/
theorem bh_isometry : bhMatrixᴴ * bhMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, bhMatrix, large_eq_twice_small, Complex.conj_ofNat,
      -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div] <;>
    ring_nf <;> rw [small_sq] <;> norm_num

/-- The first reduced output is the exact depolarizing map, on unnormalized inputs too. -/
theorem marginalA (psi : EuclideanSpace ℂ (Fin 2)) :
    cloneMarginalA (bhOutput psi) = depol (2/3) (pureDensity psi) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cloneMarginalA, traceRight, pureDensity, bhOutput, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fintype.sum_prod_type, bhMatrix, depol, oneMixed,
      Matrix.trace, large_eq_twice_small, Complex.conj_ofNat, -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div] <;>
    ring_nf <;> rw [small_sq] <;> norm_num <;> ring

/-- The second reduced output has the same exact marginal. -/
theorem marginalB (psi : EuclideanSpace ℂ (Fin 2)) :
    cloneMarginalB (bhOutput psi) = depol (2/3) (pureDensity psi) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cloneMarginalB, traceRight, traceLeft, pureDensity, bhOutput, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, bhMatrix, depol, oneMixed,
      Matrix.trace, large_eq_twice_small, Complex.conj_ofNat, -Real.sqrt_div, -Real.sqrt_div', -Real.sqrt_inv, -one_div] <;>
    ring_nf <;> rw [small_sq] <;> norm_num <;> ring


/-- Orthonormal columns preserve the full output norm. -/
theorem bh_norm (psi : EuclideanSpace ℂ (Fin 2)) : ‖bhOutput psi‖ = ‖psi‖ := by
  have hi : inner ℂ (bhOutput psi) (bhOutput psi) = inner ℂ psi psi := by
    simp only [bhOutput, EuclideanSpace.inner_eq_star_dotProduct]
    rw [Matrix.star_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      bh_isometry, Matrix.vecMul_one, dotProduct_comm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖bhOutput psi‖ ^ 2 = (inner ℂ (bhOutput psi) (bhOutput psi)).re := norm_sq_eq_re_inner (𝕜 := ℂ) (bhOutput psi)
    _ = (inner ℂ psi psi).re := congrArg Complex.re hi
    _ = ‖psi‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) psi).symm

/-- A normalized qubit's two probabilities sum to one in complex coordinates. -/
theorem qubit_normalization (psi : EuclideanSpace ℂ (Fin 2)) (hpsi : ‖psi‖ = 1) :
    psi 0 * conj (psi 0) + psi 1 * conj (psi 1) = 1 := by
  have hn : ‖psi 0‖ ^ 2 + ‖psi 1‖ ^ 2 = 1 := by
    have hn := congrArg (fun r : ℝ => r^2) hpsi
    change ‖psi‖ ^ 2 = (1:ℝ)^2 at hn
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
    simpa only [one_pow] using hn
  rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hn]
  rfl

/-- Fidelity of the actual depolarized pure input. -/
theorem fidelity_depol (psi : EuclideanSpace ℂ (Fin 2)) (hpsi : ‖psi‖ = 1) :
    pureFidelity psi (depol (2/3) (pureDensity psi)) = 5/6 := by
  have hn := qubit_normalization psi hpsi
  unfold pureFidelity effectProb
  have he : (pureDensity psi * depol (2/3) (pureDensity psi)).trace = (5/6 : ℂ) := by
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, pureDensity,
      depol, oneMixed]
    linear_combination
      (5/6 * (psi 0 * conj (psi 0) + psi 1 * conj (psi 1) + 1)) * hn
  rw [he]
  norm_num

end BHProof
end QAlgorithms.Papers.Independent.Extend50.P40

open QAlgorithms
open QAlgorithms.Papers.Independent.Extend50.P40
open QAlgorithms.Papers.Independent.Dependency50.P48 (pureFidelity)
open scoped Matrix ComplexConjugate
theorem solution :
    bhMatrixᴴ * bhMatrix = 1 ∧ IsChannel (cloneChannel bhMatrix) ∧
    (∀ psi : EuclideanSpace ℂ (Fin 2), ‖psi‖ = 1 → ‖bhOutput psi‖ = 1 ∧
      cloneMarginalA (bhOutput psi) = depol (2 / 3) (pureDensity psi) ∧
      cloneMarginalB (bhOutput psi) = depol (2 / 3) (pureDensity psi) ∧
      pureFidelity psi (cloneMarginalA (bhOutput psi)) = 5 / 6 ∧
      pureFidelity psi (cloneMarginalB (bhOutput psi)) = 5 / 6)  := by
  refine ⟨BHProof.bh_isometry, BHProof.channel_of_isometry bhMatrix BHProof.bh_isometry, ?_⟩
  intro psi hpsi
  refine ⟨(BHProof.bh_norm psi).trans hpsi, BHProof.marginalA psi,
    BHProof.marginalB psi, ?_, ?_⟩
  · rw [BHProof.marginalA]
    exact BHProof.fidelity_depol psi hpsi
  · rw [BHProof.marginalB]
    exact BHProof.fidelity_depol psi hpsi

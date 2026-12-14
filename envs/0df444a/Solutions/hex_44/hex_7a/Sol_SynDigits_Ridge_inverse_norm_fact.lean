-- Prove2me | solution 1 for SynDigits.Ridge.inverse_norm_fact
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:36:59.570887+00:00
-- url     : https://prove2.me/submissions/b9fa07cf-ca5a-4712-bbfb-f51b7c54052a

import Mathlib
import Definitions.hex_74.hex_a8.Def_GaussianMatrix_basic
import Definitions.hex_dc.hex_23.Def_SynDigits_Ridge_Model
open Matrix GaussianMatrix

open SynDigits.Ridge

open scoped RealInnerProductSpace Matrix.Norms.L2Operator

namespace P2M_447a713e

lemma inner_eigen {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) (a : Fin m → ℝ)
    (hA : ∀ j, toEuclideanCLM (𝕜 := ℝ) A (b j) = a j • b j) (x : EuclideanSpace ℝ (Fin m))
    (i : Fin m) :
    ⟪b i, toEuclideanCLM (𝕜 := ℝ) A x⟫ = a i * ⟪b i, x⟫ := by
  classical
  conv_lhs => rw [← b.sum_repr' x]
  rw [map_sum, inner_sum]
  simp_rw [map_smul, hA, real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

lemma norm_sq_eigen {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) (a : Fin m → ℝ)
    (hA : ∀ j, toEuclideanCLM (𝕜 := ℝ) A (b j) = a j • b j) (x : EuclideanSpace ℝ (Fin m)) :
    ‖toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 = ∑ i, (a i) ^ 2 * ⟪b i, x⟫ ^ 2 := by
  rw [← b.sum_sq_inner_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_eigen A b a hA x i]; ring

end P2M_447a713e

theorem solution {m : ℕ} (hm : 0 < m) (S : Matrix (Fin m) (Fin m) ℝ)
    (hS : S.PosSemidef) (lam : ℝ) (hpos : 0 < sMin S + lam) :
    (specNorm (S + lam • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹)⁻¹ = sMin S + lam := by
  classical
  set μ := hS.1.eigenvalues with hμ
  set b := hS.1.eigenvectorBasis with hb
  have hμnn : ∀ i, 0 ≤ μ i := fun i => hS.eigenvalues_nonneg i
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ μ hne
  have hSb : ∀ j, toEuclideanCLM (𝕜 := ℝ) S (b j) = μ j • b j := by
    intro j
    apply WithLp.ofLp_injective 2
    rw [ofLp_toEuclideanCLM, WithLp.ofLp_smul]
    exact hS.1.mulVec_eigenvectorBasis j
  have hbnorm : ∀ j, ‖b j‖ = 1 := fun j => b.orthonormal.1 j
  have hdot : ∀ y : Fin m → ℝ, y ⬝ᵥ y = ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
    intro y
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  have hx0 : (WithLp.ofLp (b i0)) ⬝ᵥ (WithLp.ofLp (b i0)) = 1 := by
    rw [hdot]; simp [hbnorm]
  -- Step 1: sMin S = μ i0
  have hsMin : sMin S = μ i0 := by
    unfold sMin
    apply le_antisymm
    · refine (ciInf_le ⟨0, ?_⟩ ⟨WithLp.ofLp (b i0), hx0⟩).trans ?_
      · rintro _ ⟨x, rfl⟩; exact Real.sqrt_nonneg _
      · show Real.sqrt ((S *ᵥ WithLp.ofLp (b i0)) ⬝ᵥ (S *ᵥ WithLp.ofLp (b i0))) ≤ μ i0
        have e : S *ᵥ WithLp.ofLp (b i0) = μ i0 • WithLp.ofLp (b i0) :=
          hS.1.mulVec_eigenvectorBasis i0
        rw [e, dotProduct_smul, smul_dotProduct, hx0, smul_eq_mul, smul_eq_mul, mul_one,
          Real.sqrt_mul_self (hμnn i0)]
    · have : Nonempty {x : Fin m → ℝ // x ⬝ᵥ x = 1} := ⟨⟨WithLp.ofLp (b i0), hx0⟩⟩
      apply le_ciInf
      rintro ⟨x, hx⟩
      have hX : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))‖ ^ 2 = 1 := by rw [← hdot]; exact hx
      have hSX : (S *ᵥ x) ⬝ᵥ (S *ᵥ x)
          = ‖toEuclideanCLM (𝕜 := ℝ) S (WithLp.toLp 2 x)‖ ^ 2 := by
        rw [hdot, toEuclideanCLM_toLp]
      show μ i0 ≤ Real.sqrt ((S *ᵥ x) ⬝ᵥ (S *ᵥ x))
      rw [hSX, P2M_447a713e.norm_sq_eigen S b μ hSb]
      apply Real.le_sqrt_of_sq_le
      calc μ i0 ^ 2 = μ i0 ^ 2 * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
            rw [hX, mul_one]
        _ = ∑ i, μ i0 ^ 2 * ⟪b i, (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))⟫ ^ 2 := by
            rw [← b.sum_sq_inner_right, Finset.mul_sum]
        _ ≤ ∑ i, μ i ^ 2 * ⟪b i, (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin m))⟫ ^ 2 := by
            apply Finset.sum_le_sum; intro i _
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            exact pow_le_pow_left₀ (hμnn i0) (hi0 i (Finset.mem_univ _)) 2
  -- Step 2: the shifted matrix
  set T := S + lam • (1 : Matrix (Fin m) (Fin m) ℝ) with hT
  obtain ⟨c, hc_def⟩ : ∃ c, c = μ i0 + lam := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hc_def, ← hsMin]; exact hpos
  have hTb : ∀ j, toEuclideanCLM (𝕜 := ℝ) T (b j) = (μ j + lam) • b j := by
    intro j
    rw [hT, map_add, map_smul, map_one, ContinuousLinearMap.add_apply, hSb,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, add_smul]
  have hTb0 : toEuclideanCLM (𝕜 := ℝ) T (b i0) = c • b i0 := by rw [hTb, hc_def]
  have hlow : ∀ X, c * ‖X‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) T X‖ := by
    intro X
    have h1 := P2M_447a713e.norm_sq_eigen T b (fun j => μ j + lam) hTb X
    have h2 : (c * ‖X‖) ^ 2 ≤ ‖toEuclideanCLM (𝕜 := ℝ) T X‖ ^ 2 := by
      rw [h1, mul_pow, ← b.sum_sq_inner_right, Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have : c ≤ μ i + lam := by rw [hc_def]; linarith [hi0 i (Finset.mem_univ _)]
      exact pow_le_pow_left₀ hc.le this 2
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num)).mp h2
  -- Step 3: invertibility
  have hTinj : Function.Injective T.mulVec := by
    intro y z hyz
    have h0 : T *ᵥ (y - z) = 0 := by rw [mulVec_sub]; exact sub_eq_zero.mpr hyz
    have h1 := hlow (WithLp.toLp 2 (y - z))
    have h2 : toEuclideanCLM (𝕜 := ℝ) T (WithLp.toLp 2 (y - z)) = 0 := by
      rw [toEuclideanCLM_toLp, h0]; rfl
    rw [h2, norm_zero] at h1
    have h3 : ‖(WithLp.toLp 2 (y - z) : EuclideanSpace ℝ (Fin m))‖ = 0 := by
      have := norm_nonneg (WithLp.toLp 2 (y - z) : EuclideanSpace ℝ (Fin m))
      nlinarith
    rw [norm_eq_zero] at h3
    have h4 : y - z = 0 := by
      have := congrArg WithLp.ofLp h3; simpa using this
    exact sub_eq_zero.mp h4
  have hTdet : IsUnit T.det := (isUnit_iff_isUnit_det T).mp (mulVec_injective_iff_isUnit.mp hTinj)
  have hTT : toEuclideanCLM (𝕜 := ℝ) T * toEuclideanCLM (𝕜 := ℝ) T⁻¹ = 1 := by
    rw [← map_mul, mul_nonsing_inv _ hTdet, map_one]
  have hTT' : toEuclideanCLM (𝕜 := ℝ) T⁻¹ * toEuclideanCLM (𝕜 := ℝ) T = 1 := by
    rw [← map_mul, nonsing_inv_mul _ hTdet, map_one]
  -- Step 4: the norm of the inverse
  have hnorm : ‖toEuclideanCLM (𝕜 := ℝ) T⁻¹‖ = c⁻¹ := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le)
      intro Y
      have h1 := hlow (toEuclideanCLM (𝕜 := ℝ) T⁻¹ Y)
      have h2 : toEuclideanCLM (𝕜 := ℝ) T (toEuclideanCLM (𝕜 := ℝ) T⁻¹ Y) = Y := by
        rw [← ContinuousLinearMap.mul_apply, hTT, ContinuousLinearMap.one_apply]
      rw [h2] at h1
      rw [inv_mul_eq_div, le_div_iff₀ hc]
      linarith [mul_comm c ‖toEuclideanCLM (𝕜 := ℝ) T⁻¹ Y‖]
    · have e1 : b i0 = c⁻¹ • toEuclideanCLM (𝕜 := ℝ) T (b i0) := by
        rw [hTb0, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      have e2 : toEuclideanCLM (𝕜 := ℝ) T⁻¹ (toEuclideanCLM (𝕜 := ℝ) T (b i0)) = b i0 := by
        rw [← ContinuousLinearMap.mul_apply, hTT', ContinuousLinearMap.one_apply]
      have h1 : toEuclideanCLM (𝕜 := ℝ) T⁻¹ (b i0) = c⁻¹ • b i0 := by
        calc toEuclideanCLM (𝕜 := ℝ) T⁻¹ (b i0)
            = toEuclideanCLM (𝕜 := ℝ) T⁻¹ (c⁻¹ • toEuclideanCLM (𝕜 := ℝ) T (b i0)) := by
              rw [← e1]
          _ = c⁻¹ • b i0 := by rw [map_smul, e2]
      have h3 := (toEuclideanCLM (𝕜 := ℝ) T⁻¹).le_opNorm (b i0)
      rw [h1, norm_smul, hbnorm, mul_one, mul_one, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hc)] at h3
      exact h3
  unfold specNorm
  rw [hsMin]
  have e : ‖T⁻¹‖ = ‖toEuclideanCLM (𝕜 := ℝ) T⁻¹‖ := rfl
  rw [e, hnorm, inv_inv, hc_def]

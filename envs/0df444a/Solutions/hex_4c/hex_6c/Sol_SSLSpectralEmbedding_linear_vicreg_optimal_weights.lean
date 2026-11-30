-- Prove2me | solution 1 for SSLSpectralEmbedding.linear_vicreg_optimal_weights
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T17:58:11.5005+00:00
-- url     : https://prove2.me/submissions/40a2f899-8417-4061-9254-6cfe89960643

import Mathlib
import Definitions.hex_ae.hex_34.Def_SSLSpectralEmbedding_Basic

open Matrix

namespace SSLSpectralEmbedding

theorem _root_.solution {N D : ℕ} (α γ : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ)
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : IsRelationMatrix G) (X : Matrix (Fin N) (Fin D) ℝ)
    (hX : (cov X).det ≠ 0) (hB : (linB α γ G X).PosSemidef)
    (R : Matrix (Fin D) (Fin D) ℝ) (hR : R.PosSemidef) (hRB : R * R = linB α γ G X) :
    ∀ W : Matrix (Fin D) (Fin D) ℝ,
      vicLossSq α α γ G (X * ((cov X)⁻¹ * R)) ≤ vicLossSq α α γ G (X * W) := by
  classical
  let A := cov X
  let W₀ := A⁻¹ * R
  have hs : (centering N)ᵀ = centering N := by
    unfold centering
    rw [Matrix.transpose_sub, Matrix.transpose_one]
    rfl
  have ha : Aᵀ = A := by
    simp [A, cov, Matrix.transpose_mul, hs, Matrix.mul_assoc]
  have hr : Rᵀ = R := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
  have normal : A * (W₀ * W₀ᵀ) * A = linB α γ G X := by
    have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hX
    dsimp only [W₀]
    rw [Matrix.transpose_mul, hr, Matrix.transpose_nonsing_inv, ha]
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul A hu, Matrix.mul_one]
    rw [← Matrix.mul_assoc A, Matrix.mul_nonsing_inv A hu, Matrix.one_mul, hRB]
  have covmul (W : Matrix (Fin D) (Fin D) ℝ) : cov (X * W) = Wᵀ * A * W := by
    simp [A, cov, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
  have de_vec {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hsym : ∀ i j, G j i = G i j)
      (z : Fin n → ℝ) :
      ∑ i, ∑ j, G i j * (z i - z j) ^ 2 =
        2 * ∑ j, (∑ i, z i * laplacian G i j) * z j := by
    have hL : ∀ j, (∑ i, z i * laplacian G i j) = z j * (∑ i, G j i) - ∑ i, z i * G i j := by
      intro j
      simp only [laplacian, degMat, Matrix.sub_apply, Matrix.diagonal_apply, mul_sub,
        Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [hL]
    have e1 : ∀ i j, G i j * (z i - z j) ^ 2 =
        G i j * z i ^ 2 + G i j * z j ^ 2 - 2 * (z i * G i j * z j) := by intros; ring
    simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have e2 : ∑ i, ∑ j, G i j * z j ^ 2 = ∑ i, ∑ j, G i j * z i ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
      rw [hsym]
    have e3 : ∑ j, (∑ i, z i * G i j) * z j = ∑ i, ∑ j, z i * G i j * z j := by
      simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    have e4 : ∑ j, z j * (∑ i, G j i) * z j = ∑ i, ∑ j, G i j * z i ^ 2 := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [e2, e3, e4]
    have e5 : ∑ i, ∑ j, 2 * (z i * G i j * z j) = 2 * ∑ i, ∑ j, z i * G i j * z j := by
      simp only [Finset.mul_sum]
    rw [e5]; ring

  have energy {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
      (hG : IsRelationMatrix G) (Z : Matrix (Fin n) (Fin k) ℝ) :
      pairSum G Z = 2 * (Zᵀ * laplacian G * Z).trace := by
    have hsym : ∀ i j, G j i = G i j := fun i j => by
      have := hG.1; have h := congrFun (congrFun this i) j
      simpa [Matrix.transpose_apply] using h
    unfold pairSum
    have e : ∀ i j, G i j * ∑ k, (Z i k - Z j k) ^ 2 = ∑ k, G i j * (Z i k - Z j k) ^ 2 :=
      fun i j => Finset.mul_sum _ _ _
    simp only [e]
    have e' : ∑ i, ∑ j, ∑ k, G i j * (Z i k - Z j k) ^ 2 =
        ∑ k, ∑ i, ∑ j, G i j * (Z i k - Z j k) ^ 2 := by
      calc ∑ i, ∑ j, ∑ k, G i j * (Z i k - Z j k) ^ 2
          = ∑ i, ∑ k, ∑ j, G i j * (Z i k - Z j k) ^ 2 :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
        _ = ∑ k, ∑ i, ∑ j, G i j * (Z i k - Z j k) ^ 2 := Finset.sum_comm
    rw [e']
    have ht : (Zᵀ * laplacian G * Z).trace =
        ∑ k, ∑ j, (∑ i, Z i k * laplacian G i j) * Z j k := by
      simp [Matrix.trace, Matrix.mul_apply]
    rw [ht, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => de_vec G hsym (fun i => Z i k))
  let B := linB α γ G X
  let L := Xᵀ * laplacian G * X
  let C (T : Matrix (Fin D) (Fin D) ℝ) := T * Tᵀ
  let q (J K : Matrix (Fin D) (Fin D) ℝ) := (A * J * A * K).trace
  have cyc (T M : Matrix (Fin D) (Fin D) ℝ) : (Tᵀ * M * T).trace = (M * C T).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm Tᵀ]; simp [C, Matrix.mul_assoc]
  have qsym (J K : Matrix (Fin D) (Fin D) ℝ) : q J K = q K J := by
    simpa [q, Matrix.mul_assoc] using Matrix.trace_mul_comm (A * J) (A * K)
  have qlin (J : Matrix (Fin D) (Fin D) ℝ) : q (C W₀) J = (B * J).trace := by
    dsimp only [q]; rw [normal]
  have formula (T : Matrix (Fin D) (Fin D) ℝ) :
      vicLossSq α α γ G (X * T) = α * (D + q (C T) (C T) - 2 * (B * C T).trace) := by
    let M := cov (X * T)
    have hm : Mᵀ = M := by simp [M, covmul, Matrix.transpose_mul, ha, Matrix.mul_assoc]
    have splitrow (i : Fin D) :
        (1 - M i i)^2 + (∑ j, if j = i then 0 else M i j ^ 2) =
        1 - 2 * M i i + ∑ j, M i j ^ 2 := by
      have e (j : Fin D) : (if j = i then 0 else M i j ^ 2) =
          M i j ^ 2 - (if j = i then M i j ^ 2 else 0) := by split <;> simp_all
      simp_rw [e, Finset.sum_sub_distrib]
      simp; ring
    have expn := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => splitrow i)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at expn
    have norm : (∑ i, ∑ j, M i j ^ 2) = (M * M).trace := by
      conv_rhs => enter [1, 2]; rw [← hm]
      simp [Matrix.trace, Matrix.mul_apply, pow_two]
    have quart : (M * M).trace = q (C T) (C T) := by
      change ((cov (X * T)) * (cov (X * T))).trace = _
      rw [covmul]
      simpa [q, C, Matrix.mul_assoc] using Matrix.trace_mul_comm Tᵀ (A * T * Tᵀ * A * T)
    have lin : M.trace = (A * C T).trace := by
      simpa only [M, covmul] using cyc T A
    have dir : pairSum G (X * T) = 2 * (L * C T).trace := by
      rw [energy G hG]; congr 1
      simpa [L, Matrix.transpose_mul, Matrix.mul_assoc] using cyc T L
    have eb : (B * C T).trace = (A * C T).trace - γ / (α * N) * (L * C T).trace := by
      simp [B, linB, A, L, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul]
    have coef : α * (γ / (α * (N : ℝ))) = γ / N := by
      rw [div_mul_eq_div_div]; field_simp
    rw [norm, quart] at expn
    change (∑ i, (1 - M i i)^2) + _ = (D : ℝ) - 2 * M.trace + _ at expn
    rw [lin] at expn
    unfold vicLossSq covTerm invTerm
    rw [dir, eb]
    change α * (∑ i, (1 - M i i)^2) + α * (∑ i, ∑ j, if j = i then 0 else M i j ^ 2) + _ = _
    linear_combination α * expn - 2 * (L * C T).trace * coef
  intro W
  let J := C W - C W₀
  have symJ : Jᵀ = J := by simp [J, C, Matrix.transpose_sub, Matrix.transpose_mul]
  have nonneg : 0 ≤ q J J := by
    let H := centering N
    let O : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun _ _ => 1 / (N : ℝ)
    have oo : O * O = O := by
      ext i j; simp [O, Matrix.mul_apply]; by_cases h : (N : ℝ) = 0 <;> simp [h, mul_assoc]
    have idem : H * H = H := by
      change (1 - O) * (1 - O) = 1 - O
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, oo, sub_self, sub_zero]
    let V := H * X
    have gram : A = (1 / (N : ℝ)) • (Vᵀ * V) := by
      simp only [A, cov, V, Matrix.transpose_mul, show Hᵀ = H from hs]
      congr 1; simp [← Matrix.mul_assoc, Matrix.mul_assoc Xᵀ H H, idem, H]
    let F := V * J * Vᵀ
    have symF : Fᵀ = F := by simp [F, Matrix.transpose_mul, symJ, Matrix.mul_assoc]
    have pf := (Matrix.posSemidef_conjTranspose_mul_self F).trace_nonneg
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, symF] at pf
    have tr : (Vᵀ * V * J * (Vᵀ * V) * J).trace = (F * F).trace := by
      simpa [F, Matrix.mul_assoc] using Matrix.trace_mul_comm Vᵀ (V * J * Vᵀ * V * J)
    dsimp only [q]; rw [gram]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, tr]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) pf)
  have diff : q J J = q (C W) (C W) - q (C W₀) (C W) - q (C W) (C W₀) + q (C W₀) (C W₀) := by
    simp [J, q, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]; ring
  rw [diff, qsym (C W) (C W₀), qlin, qlin] at nonneg
  change vicLossSq α α γ G (X * W₀) ≤ _
  rw [formula, formula, qlin]
  linarith [mul_nonneg hα.le nonneg]

end SSLSpectralEmbedding

-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.purification
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T22:17:11.865758+00:00
-- url     : https://prove2.me/submissions/28e4a4b9-38de-4a49-aa8c-1a4205692576

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
noncomputable section
open Matrix QAlgorithms
open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator MatrixOrder Kronecker
open QAlgorithms.Papers.Independent.Intakethird100.P51
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Information100.P56 (entropy holevo IsLaw)
open QAlgorithms.Papers.Independent.Information100.P27 (average shannon)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy marginalAB channelAdjoint IsSupported)
open QAlgorithms.Papers.Independent.Dependency50.P35 (marginalAC)
open QAlgorithms.Papers.Independent.Gap48.P19 (shannonNats)
open QAlgorithms.Papers.Independent.Gap48.P33 (measurementInformation)
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false

variable {I : Type} [Fintype I] [DecidableEq I]

private lemma rootHerm (X : Mat I) : (cfc Real.sqrt X).IsHermitian :=
  cfc_predicate _ _

private lemma rootSq {X : Mat I} (h : X.PosSemidef) :
    cfc Real.sqrt X * cfc Real.sqrt X = X := by
  rw [h.1.cfc_eq]
  conv => rhs; rw [h.1.spectral_theorem]
  simp only [Matrix.IsHermitian.cfc, ← map_mul, diagonal_mul_diagonal]
  congr 2
  ext i
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (h.eigenvalues_nonneg i)]
variable {B C : Type} [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]

-- A rectangular intertwiner also intertwines finite functional calculus.
private lemma transport {X : Mat B} {Y : Mat C} (hx : X.IsHermitian)
    (hy : Y.IsHermitian) (U : Matrix B C ℂ) (h : X * U = U * Y) (f : ℝ → ℝ) :
    cfc f X * U = U * cfc f Y := by
  let V : Mat B := hx.eigenvectorUnitary
  let W : Mat C := hy.eigenvectorUnitary
  have vl : Vᴴ * V = 1 := Unitary.coe_star_mul_self hx.eigenvectorUnitary
  have vr : V * Vᴴ = 1 := Unitary.coe_mul_star_self hx.eigenvectorUnitary
  have wl : Wᴴ * W = 1 := Unitary.coe_star_mul_self hy.eigenvectorUnitary
  have wr : W * Wᴴ = 1 := Unitary.coe_mul_star_self hy.eigenvectorUnitary
  let D := Vᴴ * U * W
  have e : U = V * D * Wᴴ := by
    unfold D
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, vr, Matrix.one_mul, Matrix.mul_assoc, wr, Matrix.mul_one]
  have q : diagonal (fun i => (hx.eigenvalues i : ℂ)) * D =
      D * diagonal (fun j => (hy.eigenvalues j : ℂ)) := by
    have a : Vᴴ * X = diagonal (fun i => (hx.eigenvalues i : ℂ)) * Vᴴ := by
      have z : X = V * diagonal (fun i => (hx.eigenvalues i : ℂ)) * Vᴴ := hx.spectral_theorem
      conv => lhs; rhs; rw [z]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, vl, Matrix.one_mul]
    have b : Y * W = W * diagonal (fun j => (hy.eigenvalues j : ℂ)) := by
      have z : Y = W * diagonal (fun j => (hy.eigenvalues j : ℂ)) * Wᴴ := hy.spectral_theorem
      conv => lhs; lhs; rw [z]
      rw [Matrix.mul_assoc, wl, Matrix.mul_one]
    unfold D
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a, Matrix.mul_assoc Vᴴ X U, h]
    simp only [Matrix.mul_assoc, b]
  have qf : diagonal (fun i => (f (hx.eigenvalues i) : ℂ)) * D =
      D * diagonal (fun j => (f (hy.eigenvalues j) : ℂ)) := by
    ext i j
    have eq := congrArg (fun Z : Matrix B C ℂ => Z i j) q
    simp only [diagonal_mul, mul_diagonal] at eq ⊢
    by_cases n : D i j = 0
    · simp [n]
    rw [mul_comm] at eq
    rw [Complex.ofReal_injective (mul_left_cancel₀ n eq), mul_comm]
  have fx : cfc f X = V * diagonal (fun i => (f (hx.eigenvalues i) : ℂ)) * Vᴴ := by
    rw [hx.cfc_eq]; rfl
  have fy : cfc f Y = W * diagonal (fun j => (f (hy.eigenvalues j) : ℂ)) * Wᴴ := by
    rw [hy.cfc_eq]; rfl
  rw [fx, fy, e]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᴴ V, vl, Matrix.one_mul, ← Matrix.mul_assoc Wᴴ W, wl,
    Matrix.one_mul, ← Matrix.mul_assoc (diagonal _) D, qf, Matrix.mul_assoc]
private lemma xlog {X : Mat B} (h : X.PosSemidef) :
    cfc (fun x : ℝ => x * Real.log x) X = X * CFC.log X := by
  unfold CFC.log
  rw [h.1.cfc_eq, h.1.cfc_eq]
  conv => rhs; lhs; rw [h.1.spectral_theorem]
  simp only [Matrix.IsHermitian.cfc, ← map_mul, diagonal_mul_diagonal]
  congr 2
  ext i
  simp

open QAlgorithms.Papers.Independent.Dependency50.P21 (spectralFunction)
-- Evaluate spectral functions using any unitary diagonalization.
private lemma eval_diag {X U : Mat I} (hX : X.IsHermitian)
    (u : U * Uᴴ = 1) (d : I → ℝ)
    (hd : X * U = U * diagonal (fun i => (d i : ℂ))) (f : ℝ → ℂ) :
    spectralFunction f X = U * diagonal (fun i => f (d i)) * Uᴴ := by
  let V : Mat I := hX.eigenvectorUnitary
  have v : V * Vᴴ = 1 := Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have v' : Vᴴ * V = 1 := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hx : X = V * diagonal (fun i => (hX.eigenvalues i : ℂ)) * Vᴴ := hX.spectral_theorem
  have hv : Vᴴ * X = diagonal (fun i => (hX.eigenvalues i : ℂ)) * Vᴴ := by
    conv => lhs; rw [hx]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, v', Matrix.one_mul]
  have h : diagonal (fun i => (hX.eigenvalues i : ℂ)) * (Vᴴ * U) =
      (Vᴴ * U) * diagonal (fun i => (d i : ℂ)) := by
    rw [← Matrix.mul_assoc, ← hv, Matrix.mul_assoc, hd, Matrix.mul_assoc]
  have hf : diagonal (fun i => f (hX.eigenvalues i)) * (Vᴴ * U) =
      (Vᴴ * U) * diagonal (fun i => f (d i)) := by
    ext i j
    have hij := congrArg (fun T : Mat I => T i j) h
    simp only [diagonal_mul, mul_diagonal] at hij ⊢
    by_cases z : (Vᴴ * U) i j = 0
    · simp [z]
    rw [mul_comm] at hij
    rw [Complex.ofReal_injective (mul_left_cancel₀ z hij), mul_comm]
  unfold spectralFunction
  rw [dif_pos hX]
  change V * _ * Vᴴ = _
  calc
    _ = V * (diagonal (fun i => f (hX.eigenvalues i)) * (Vᴴ * U)) * Uᴴ := by
      simp only [Matrix.mul_assoc, u, Matrix.mul_one]
    _ = _ := by rw [hf, ← Matrix.mul_assoc, ← Matrix.mul_assoc, v, Matrix.one_mul]

private lemma cf {X : Mat I} (h : X.IsHermitian) (f : ℝ → ℝ) :
    cfc f X = spectralFunction (fun x => (f x : ℂ)) X := by
  rw [h.cfc_eq, spectralFunction, dif_pos h]
  rfl

private lemma ent_transpose {X : Mat I} (h : X.IsHermitian) :
    entropy Xᵀ = entropy X := by
  let V : Mat I := h.eigenvectorUnitary
  have l : Vᴴ * V = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have r : V * Vᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have e : X = V * diagonal (fun i => (h.eigenvalues i : ℂ)) * Vᴴ := h.spectral_theorem
  have vt : Vᴴᵀᴴ = Vᵀ := by ext; simp
  have ut : Vᴴᵀ * Vᴴᵀᴴ = 1 := by
    rw [vt, ← transpose_mul, r, transpose_one]
  have et : Xᵀ * Vᴴᵀ = Vᴴᵀ * diagonal (fun i => (h.eigenvalues i : ℂ)) := by
    rw [← transpose_mul]
    conv => lhs; rw [e]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, l,
      Matrix.one_mul, transpose_mul, diagonal_transpose]
  unfold entropy
  rw [cf h.transpose, eval_diag h.transpose ut h.eigenvalues et, h.cfc_eq]
  change _ = -(Matrix.trace (V * diagonal (fun i => ((h.eigenvalues i * Real.log (h.eigenvalues i) : ℝ) : ℂ)) * Vᴴ)).re
  rw [vt,
    ← trace_transpose (V * _ * Vᴴ), transpose_mul, transpose_mul, diagonal_transpose, Matrix.mul_assoc]

private lemma ent_pair (M : Matrix B C ℂ) :
    entropy (M * Mᴴ) = entropy (Mᴴ * M)ᵀ := by
  have a := posSemidef_self_mul_conjTranspose M
  have b := posSemidef_conjTranspose_mul_self M
  have e := transport a.1 b.1 M (Matrix.mul_assoc _ _ _) Real.log
  rw [ent_transpose b.1, entropy, entropy, xlog a, xlog b]
  unfold CFC.log
  rw [trace_mul_comm (_ * Mᴴ), ← Matrix.mul_assoc, e, trace_mul_comm (_ * _) Mᴴ, ← Matrix.mul_assoc]

private def coeffVec (M : Matrix B C ℂ) : EuclideanSpace ℂ (B × C) :=
  WithLp.toLp 2 (fun p => M p.1 p.2)

private lemma margR (M : Matrix B C ℂ) : traceRight (pureDensity (coeffVec M)) = M * Mᴴ := by
  ext i j
  simp [traceRight, pureDensity, coeffVec, Matrix.mul_apply]

private lemma margL (M : Matrix B C ℂ) : traceLeft (pureDensity (coeffVec M)) = (Mᴴ * M)ᵀ := by
  ext i j
  simp [traceLeft, pureDensity, coeffVec, Matrix.mul_apply, mul_comm]

theorem solution {A B : Type}
    [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] (rho : Mat A) (h : IsDensityMatrix rho) :
    (∃ m : ℕ, 0 < m ∧ ∃ psi : EuclideanSpace ℂ (A × Fin m),
      ‖psi‖ = 1 ∧ traceRight (pureDensity psi) = rho ∧
        entropy (traceLeft (pureDensity psi)) = entropy rho) ∧
    (∀ psi : EuclideanSpace ℂ (A × B), ‖psi‖ = 1 →
      entropy (traceRight (pureDensity psi)) = entropy (traceLeft (pureDensity psi))) := by
  have pair {D : Type} [Fintype D] [DecidableEq D] (M : Matrix A D ℂ) :
      entropy (traceRight (pureDensity (coeffVec M))) = entropy (traceLeft (pureDensity (coeffVec M))) := by
    rw [margR, margL, ent_pair]
  refine ⟨?_,fun psi _ => pair (of fun a b => psi (a,b))⟩
  let e := (Fintype.equivFin A).symm
  let R := cfc Real.sqrt rho
  let M : Matrix A (Fin (Fintype.card A)) ℂ := R.submatrix id e
  have m : M * Mᴴ = rho := by
    calc
      _ = R * Rᴴ := by
        ext i j
        simp only [Matrix.mul_apply, conjTranspose_apply, starRingEnd_apply]
        exact e.sum_comp (fun k => R i k * star (R j k))
      _ = rho := by unfold R; rw [(rootHerm _).eq, rootSq h.1]
  refine ⟨Fintype.card A, Fintype.card_pos, coeffVec M, ?_, (margR M).trans m, ?_⟩
  · have z := congrArg Complex.re (m ▸ h.2 : (M * Mᴴ).trace = 1)
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, one_pow]
    simpa [Matrix.trace, Matrix.mul_apply, Complex.re_sum, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, Fintype.sum_prod_type, coeffVec] using z
  rw [← pair M, margR, m]

end

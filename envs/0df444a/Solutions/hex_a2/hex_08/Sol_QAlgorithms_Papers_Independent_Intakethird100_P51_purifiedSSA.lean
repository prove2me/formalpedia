-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.purifiedSSA
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T22:21:03.563795+00:00
-- url     : https://prove2.me/submissions/42a9e6fe-88c9-4bd1-8d1e-4acec8e19a5c

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
import Theorems.hex_84.hex_6b.Thm_QAlgorithms_Papers_Independent_Claimed50_P12_backgroundSSA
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

open QAlgorithms.Papers.Independent.Claimed50.P12 (cmi backgroundSSA)

private lemma bits {I : Type} [Fintype I] [DecidableEq I] (X : Mat I) :
    entropy X = vnEntropy X * Real.log 2 := by
  have hn : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have eq : cfc (fun x : ℝ => x * Real.log x) X =
      (Real.log 2 : ℂ) • cfc (fun x : ℝ => x * Real.logb 2 x) X := by
    by_cases h : X.IsHermitian
    · rw [h.cfc_eq, h.cfc_eq]
      change (_ * diagonal (fun i => ((h.eigenvalues i * Real.log (h.eigenvalues i) : ℝ) : ℂ)) * _ : Mat I) =
        _ • (_ * diagonal (fun i => ((h.eigenvalues i * Real.logb 2 (h.eigenvalues i) : ℝ) : ℂ)) * _ : Mat I)
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst j
        simp only [diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, Real.logb, ← Complex.ofReal_mul]
        apply congrArg Complex.ofReal
        field_simp
      simp [hij]
    have hh : ¬ IsSelfAdjoint X := h
    rw [cfc_apply_of_not_predicate _ hh, cfc_apply_of_not_predicate _ hh, smul_zero]
  rw [entropy, eq, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, vnEntropy, mul_comm, neg_mul]

private lemma generalSSA {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [Nonempty A] [Nonempty B] [Nonempty C]
    (X : Mat (A × B × C)) (h : IsDensityMatrix X) : 0 ≤ ssaGap X := by
  have k := mul_nonneg (backgroundSSA X h) (Real.log_pos (show (1:ℝ) < 2 by norm_num)).le
  unfold cmi at k
  simp only [ssaGap,bits]
  linarith

theorem solution {A B C D : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D] (psi : EuclideanSpace ℂ (A × (B × (C × D)))) (h : ‖psi‖ = 1) :
    let rho := pureDensity psi
    WeakMonotonicity (marginalABD rho) ∧
      (0 ≤ ssaGap (marginalABC rho) ↔ WeakMonotonicity (marginalABD rho)) := by
  let X := pureDensity psi
  let R := marginalABC X
  let W := marginalABD X
  let M : Matrix (A × B × C) D ℂ := of fun i d => psi (i.1,i.2.1,i.2.2,d)
  let N : Matrix (A × D) (B × C) ℂ := of fun i j => psi (i.1,j.1,j.2,i.2)
  have r : R = M * Mᴴ := by
    ext i j
    simp [R, X, marginalABC, pureDensity, M, Matrix.mul_apply]
  have tr : R.trace = 1 := by
    have z : ((‖psi‖ ^ 2 : ℝ) : ℂ) = 1 := by simp [h]
    rw [← z, EuclideanSpace.norm_sq_eq]
    simp [R,X,Matrix.trace,marginalABC,pureDensity,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Fintype.sum_prod_type]
  have s := generalSSA R ⟨r.symm ▸ posSemidef_self_mul_conjTranspose M,tr⟩
  have d : traceLeft (traceLeft W) = (Mᴴ * M)ᵀ := by
    ext i j
    simp [traceLeft,W,X,marginalABD,pureDensity,M,Matrix.mul_apply,Fintype.sum_prod_type,mul_comm]
    rw [Finset.sum_comm]
  have ab : marginalAB W = marginalAB R := by
    ext i j
    exact Finset.sum_comm
  have b : traceRight (traceLeft W) = traceRight (traceLeft R) := by
    ext i j
    simp [W,R,traceLeft,traceRight,marginalABC,marginalABD]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun c a => ∑ d, X (a,i,c,d) (a,j,c,d))]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  have ad : marginalAC W = N * Nᴴ := by
    ext i j
    simp [marginalAC,W,X,marginalABD,pureDensity,N,Matrix.mul_apply,Fintype.sum_prod_type]
  have bc : traceLeft R = (Nᴴ * N)ᵀ := by
    ext i j
    simp [traceLeft,R,X,marginalABC,pureDensity,N,Matrix.mul_apply,Fintype.sum_prod_type,mul_comm]
  have weak : WeakMonotonicity W := by
    rw [WeakMonotonicity, d, b, ab, ad, ← ent_pair M, ent_pair N, ← bc, ← r]
    unfold ssaGap at s
    linarith
  exact ⟨weak, iff_of_true s weak⟩

end

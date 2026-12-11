-- Prove2me | solution 1 for MFInterchange.lemma_G_3
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T00:47:14.564454+00:00
-- url     : https://prove2.me/submissions/ee605e31-28a7-45c5-99d6-fa3e80c6a8cc

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

noncomputable section
open scoped ComplexConjugate Matrix
namespace Matrix
variable {𝕜 m n l : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- The explicit squared Frobenius norm `‖A‖_F² = ∑ i, ∑ j, ‖A i j‖²` of a matrix
`A : Matrix m n 𝕜`, callable without opening a scoped `Norm` instance. -/
def frobNormSqOf (A : Matrix m n 𝕜) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

/-- Definitional unfolding of `Matrix.frobNormSqOf`. -/
theorem frobNormSqOf_def (A : Matrix m n 𝕜) :
    frobNormSqOf A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rfl

/-- The explicit Frobenius norm `‖A‖_F = √(∑ i, ∑ j, ‖A i j‖²)` of a matrix
`A : Matrix m n 𝕜`, callable without opening a scoped `Norm` instance. -/
def frobNormOf (A : Matrix m n 𝕜) : ℝ :=
  Real.sqrt (frobNormSqOf A)

/-- Definitional unfolding of `Matrix.frobNormOf`. -/
theorem frobNormOf_def (A : Matrix m n 𝕜) :
    frobNormOf A = Real.sqrt (frobNormSqOf A) := by
  rfl

open scoped Matrix.Norms.Frobenius in
/-- `Matrix.frobNormOf` coincides with the scoped Mathlib Frobenius norm. -/
theorem frobNormOf_eq_frobenius_norm (A : Matrix m n 𝕜) :
    frobNormOf A = ‖A‖ := by
  rw [frobNormOf_def, frobNormSqOf_def, frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

theorem re_trace_conjTranspose_mul_self (A : Matrix m n 𝕜) :
    RCLike.re (Aᴴ * A).trace = frobNormSqOf A := by
  change RCLike.re (∑ j, ∑ i, conj (A i j) * A i j) = ∑ i, ∑ j, ‖A i j‖ ^ 2
  rw [Finset.sum_comm (f := fun i j ↦ ‖A i j‖ ^ 2)]
  simp only [map_sum, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

@[simp]
theorem frobNormSqOf_conjTranspose (A : Matrix m n 𝕜) : frobNormSqOf Aᴴ = frobNormSqOf A := by
  rw [frobNormSqOf_def, frobNormSqOf_def, Finset.sum_comm]
  simp [conjTranspose_apply]

@[simp]
theorem frobNormOf_conjTranspose (A : Matrix m n 𝕜) : frobNormOf Aᴴ = frobNormOf A := by
  simp [frobNormOf_def]

theorem frobNormOf_add_le (A B : Matrix m n 𝕜) :
    frobNormOf (A + B) ≤ frobNormOf A + frobNormOf B := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [frobNormOf_eq_frobenius_norm] using norm_add_le A B

private theorem frobNormSqOf_eq_sum_col_sq (A : Matrix m n 𝕜) :
    frobNormSqOf A = ∑ j : n, ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ ^ 2 := by
  rw [frobNormSqOf_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]

open scoped Matrix.Norms.L2Operator in
/-- **Strong left operator-Frobenius bound**: `‖A B‖_F ≤ ‖A‖_op ‖B‖_F` for any rectangular
matrices `A : Matrix m n 𝕜` and `B : Matrix n l 𝕜`. -/
theorem frobNormOf_mul_le_l2OpNorm_mul [DecidableEq n] [Fintype l]
    (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
    frobNormOf (A * B) ≤ ‖A‖ * frobNormOf B := by
  rw [frobNormOf_def, frobNormOf_def, ← Real.sqrt_sq (norm_nonneg A),
    ← Real.sqrt_mul (sq_nonneg ‖A‖)]
  refine Real.sqrt_le_sqrt ?_
  rw [frobNormSqOf_eq_sum_col_sq (A * B), frobNormSqOf_eq_sum_col_sq B, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcol :
      WithLp.toLp 2 (fun i : m ↦ (A * B) i k) =
        (EuclideanSpace.equiv m 𝕜).symm (A *ᵥ (WithLp.toLp 2 (fun j : n ↦ B j k))) := by
    ext i
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol]
  have hbound := A.l2_opNorm_mulVec (WithLp.toLp 2 (fun j : n ↦ B j k))
  calc
    ‖(EuclideanSpace.equiv m 𝕜).symm (A *ᵥ (WithLp.toLp 2 (fun j : n ↦ B j k)))‖ ^ 2
        ≤ (‖A‖ * ‖WithLp.toLp 2 (fun j : n ↦ B j k)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ = ‖A‖ ^ 2 * ‖WithLp.toLp 2 (fun j : n ↦ B j k)‖ ^ 2 := mul_pow ..

open scoped Matrix.Norms.L2Operator in
/-- **Strong right operator-Frobenius bound**: `‖A B‖_F ≤ ‖A‖_F ‖B‖_op` for any rectangular
matrices `A : Matrix m n 𝕜` and `B : Matrix n l 𝕜`. -/
theorem frobNormOf_mul_le_mul_l2OpNorm [DecidableEq l] [Fintype l]
    (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
    frobNormOf (A * B) ≤ frobNormOf A * ‖B‖ := by
  classical
  calc
    frobNormOf (A * B) = frobNormOf (A * B)ᴴ := (frobNormOf_conjTranspose _).symm
    _ = frobNormOf (Bᴴ * Aᴴ) := by rw [conjTranspose_mul]
    _ ≤ ‖Bᴴ‖ * frobNormOf Aᴴ := frobNormOf_mul_le_l2OpNorm_mul Bᴴ Aᴴ
    _ = frobNormOf A * ‖B‖ := by rw [l2_opNorm_conjTranspose, frobNormOf_conjTranspose, mul_comm]

end Matrix

end

namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis
open SysBathGibbs (hsNorm kmsNorm gibbsPow)
open scoped Matrix Matrix.Norms.L2Operator

private theorem hsNorm_eq_frob {d : Type} [Fintype d] [DecidableEq d] (D : Matrix d d ℂ) :
    hsNorm D = frobNormOf D := by
  rw [hsNorm, frobNormOf_def, ← re_trace_conjTranspose_mul_self]
  rfl

/-- The two conjugation bounds used by the product rule give a dimension-independent
bound in the platform's KMS norm, for any matrix and any real parameter. -/
theorem kms_product_bound {d : Type} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) (β c : ℝ) (A B X : Matrix d d ℂ)
    (ha : opNorm (NormedSpace.exp ((-((β / 4 : ℝ) : ℂ)) • H) * A *
      NormedSpace.exp (((β / 4 : ℝ) : ℂ) • H)) ≤ c)
    (hb : opNorm (NormedSpace.exp (((β / 4 : ℝ) : ℂ) • H) * B *
      NormedSpace.exp ((-((β / 4 : ℝ) : ℂ)) • H)) ≤ c) :
    kmsNorm β H (A * B * X - X * (A * B)) ^ 2 ≤
      2 * c ^ 2 * (kmsNorm β H (A * X - X * A) ^ 2 + kmsNorm β H (B * X - X * B) ^ 2) := by
  let T := (((β / 4 : ℝ) : ℂ)) • H
  let U := NormedSpace.exp (-T)
  let V := NormedSpace.exp T
  let r := ((((NormedSpace.exp ((-(β : ℂ)) • H)).trace.re ^ (-(1 / 4) : ℝ) : ℝ) : ℂ))
  let Q := gibbsPow β H (1 / 4)
  let D := fun J : Matrix d d ℂ ↦ J * X - X * J
  have hQ : Q = r • U := by simp only [Q, r, U, T, gibbsPow, ← neg_smul, one_div_mul_eq_div]
  have hUV : U * V = 1 := by
    rw [show U * V = NormedSpace.exp (-T + T) from (Matrix.exp_add_of_commute _ _ (Commute.refl T).neg_left).symm,
      neg_add_cancel, NormedSpace.exp_zero]
  have hVU : V * U = 1 := by
    rw [show V * U = NormedSpace.exp (T + -T) from (Matrix.exp_add_of_commute _ _ (Commute.refl T).neg_right).symm,
      add_neg_cancel, NormedSpace.exp_zero]
  have hprod : Q * D (A * B) * Q =
      (U * A * V) * (Q * D B * Q) + (Q * D A * Q) * (V * B * U) := by
    have h₁ : (U * A * V) * (U * D B * U) = (U * A) * (D B * U) := by
      simp only [mul_assoc, ← mul_assoc V U, hVU, one_mul]
    have h₂ : (U * D A * U) * (V * B * U) = (U * D A) * (B * U) := by
      simp only [mul_assoc, ← mul_assoc U V, hUV, one_mul]
    simp only [hQ, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, h₁, h₂]
    dsimp [D]
    congr 2
    noncomm_ring
  have ha' : ‖U * A * V‖ ≤ c := by
    simpa only [U, V, T, neg_smul, opNorm, Matrix.l2_opNorm_toEuclideanCLM] using ha
  have hb' : ‖V * B * U‖ ≤ c := by
    simpa only [U, V, T, neg_smul, opNorm, Matrix.l2_opNorm_toEuclideanCLM] using hb
  let f := fun J : Matrix d d ℂ ↦ frobNormOf (Q * D J * Q)
  have hf (J : Matrix d d ℂ) : 0 ≤ f J := Real.sqrt_nonneg _
  have h (J : Matrix d d ℂ) : kmsNorm β H (D J) = f J := hsNorm_eq_frob _
  have hle : f (A * B) ≤ c * (f A + f B) := calc
    _ ≤ frobNormOf ((U * A * V) * (Q * D B * Q)) + frobNormOf ((Q * D A * Q) * (V * B * U)) := by
      unfold f
      rw [hprod]
      exact frobNormOf_add_le _ _
    _ ≤ ‖U * A * V‖ * f B + f A * ‖V * B * U‖ :=
      add_le_add (frobNormOf_mul_le_l2OpNorm_mul _ _) (frobNormOf_mul_le_mul_l2OpNorm _ _)
    _ ≤ c * f B + f A * c := add_le_add (mul_le_mul_of_nonneg_right ha' (hf B))
      (mul_le_mul_of_nonneg_left hb' (hf A))
    _ = _ := by ring
  change kmsNorm β H (D (A * B)) ^ 2 ≤ 2 * c ^ 2 * (kmsNorm β H (D A) ^ 2 + kmsNorm β H (D B) ^ 2)
  simp only [h]
  calc
    _ ≤ (c * (f A + f B)) ^ 2 := pow_le_pow_left₀ (hf (A * B)) hle 2
    _ ≤ _ := by
      rw [mul_pow, mul_assoc 2 (c ^ 2), mul_left_comm 2 (c ^ 2)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
      nlinarith [sq_nonneg (f A - f B)]


open scoped MatrixOrder ComplexOrder
private theorem quarter_conjugate {ι : Type} [Fintype ι] [DecidableEq ι]
    (H A : Matrix ι ι ℂ) (hH : H.IsHermitian) (β s : ℝ) :
    gibbsPow β H s * A * gibbsPow β H (-s) =
      NormedSpace.exp ((-((s * β : ℝ) : ℂ)) • H) * A *
      NormedSpace.exp (((s * β : ℝ) : ℂ) • H) := by
  cases isEmpty_or_nonempty ι with
  | inl he => exact Subsingleton.elim _ _
  | inr he =>
    let Z := (NormedSpace.exp ((-(β : ℂ)) • H)).trace.re
    have h := hH.smul (show IsSelfAdjoint (-(β : ℂ)) by simp [IsSelfAdjoint])
    have hp : (NormedSpace.exp ((-(β : ℂ)) • H)).PosDef :=
      h.isSelfAdjoint.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)
    have hz : 0 < Z := (Complex.pos_iff.mp hp.trace_pos).1
    simp only [gibbsPow, neg_neg, neg_mul, Complex.ofReal_neg, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    change (((Z ^ s : ℝ) : ℂ) * ((Z ^ (-s) : ℝ) : ℂ)) • (_ : Matrix ι ι ℂ) = _
    rw [← Complex.ofReal_mul, ← Real.rpow_add hz, add_neg_cancel, Real.rpow_zero,
      Complex.ofReal_one, one_smul]

end DaviesMissionPort
open MFInterchange DaviesMissionPort Matrix

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (β : ℝ) (hβ : 0 < β) (A₁ A₂ O : Matrix ι ι ℂ) (Γ : ℝ) (h₁ : modNorm β H A₁ ≤ Γ)
    (h₂ : modNorm β H A₂ ≤ Γ) :
    SysBathGibbs.kmsNorm β H (SysBathGibbs.comm (A₁ * A₂) O) ^ 2 ≤
      2 * Γ ^ 2 * (SysBathGibbs.kmsNorm β H (SysBathGibbs.comm A₁ O) ^ 2 +
        SysBathGibbs.kmsNorm β H (SysBathGibbs.comm A₂ O) ^ 2) := by
  apply DaviesMissionPort.kms_product_bound
  · have e := quarter_conjugate H A₁ hH β (1 / 4)
    simp only [one_div_mul_eq_div] at e
    apply (congrArg DaviesMFHeis.opNorm e).ge.trans
    simpa only [modNorm, neg_div] using (le_max_right _ _).trans h₁
  · have e := quarter_conjugate H A₂ hH β (-1 / 4)
    simp only [neg_div, neg_neg, neg_mul, one_div_mul_eq_div, Complex.ofReal_neg] at e
    apply (congrArg DaviesMFHeis.opNorm e).ge.trans
    simpa only [modNorm, neg_div] using (le_max_left _ _).trans h₂

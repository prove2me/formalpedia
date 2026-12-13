-- Prove2me | solution 1 for TransducerLCU.hermitianCayleyFeedback
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-13T13:57:27.620665+00:00
-- url     : https://prove2.me/submissions/ab4ef15d-09bd-495a-903d-a150e87f930a

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator ComplexOrder

set_option maxHeartbeats 600000 in
theorem solution {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Y : Matrix A A ℂ) (X : Matrix A B ℂ) (Z : Matrix B B ℂ)
    (hY : Yᴴ = Y) (hXX : X * Xᴴ = 1 - Y * Y) (hZX : Z * Xᴴ = -(Xᴴ * Y)) :
    let R := (1 + Complex.I • Y)⁻¹
    let C := Complex.I • (Xᴴ * R)
    let J := Matrix.fromRows (1 : Matrix A A ℂ) C
    IsUnit (1 + Complex.I • Y) ∧
      Complex.I • (Xᴴ + Z * C) = C ∧
      (-Complex.I) • (Y + X * C) = cayley Y ∧
      Jᴴ * J = (2 : ℂ) • (1 + Y * Y)⁻¹ := by
  dsimp only
  let L : Matrix A A ℂ := 1 + Complex.I • Y
  let K : Matrix A A ℂ := 1 - Complex.I • Y
  let R := L⁻¹
  let C := Complex.I • (Xᴴ * R)
  have hKL : K * L = 1 + Y * Y := by
    dsimp only [K,L]
    simp only [sub_mul, mul_add, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  have hLK : L * K = 1 + Y * Y := by
    dsimp only [K,L]
    simp only [mul_sub, add_mul, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  have hPos : (1 + Y * Y).PosDef :=
    Matrix.PosDef.one.add_posSemidef (by simpa only [hY] using Matrix.posSemidef_conjTranspose_mul_self Y)
  have hL : IsUnit L := by
    have hu : IsUnit (K * L) := by rw [hKL]; exact hPos.isUnit
    exact isUnit_of_mul_isUnit_right hu
  have hLR : L * R = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det L).mp hL)
  have hRsplit : R + Complex.I • (Y * R) = 1 := by
    simpa [L, add_mul, Matrix.smul_mul] using hLR
  have hRec : Complex.I • (Xᴴ + Z * C) = C := by
    have h : Xᴴ * R + Complex.I • (Xᴴ * (Y * R)) = Xᴴ := by
      simpa only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one] using
        congrArg (fun M : Matrix A A ℂ => Xᴴ * M) hRsplit
    change Complex.I • (Xᴴ + Z * (Complex.I • (Xᴴ * R))) = Complex.I • (Xᴴ * R)
    congr 1
    rw [Matrix.mul_smul, ← Matrix.mul_assoc Z, hZX, Matrix.neg_mul, smul_neg,
      Matrix.mul_assoc]
    exact (eq_sub_of_add_eq h).symm
  have hYeq : Y * R + Complex.I • (Y * Y * R) = Y := by
    have h := congrArg (fun M : Matrix A A ℂ => Y * M) hRsplit
    simpa [mul_add, Matrix.mul_smul, ← Matrix.mul_assoc] using h
  have hXeq : X * C = Complex.I • ((1 - Y * Y) * R) := by
    rw [show C = Complex.I • (Xᴴ * R) by rfl, Matrix.mul_smul, ← Matrix.mul_assoc X, hXX]
  have hPublic : (-Complex.I) • (Y + X * C) = cayley Y := by
    rw [hXeq]
    unfold cayley
    change _ = K * R
    calc
      _ = (-Complex.I) •
          (Y * R + Complex.I • (Y * Y * R) + Complex.I • ((1 - Y * Y) * R)) :=
        congrArg (fun M => (-Complex.I) • (M + Complex.I • ((1 - Y * Y) * R))) hYeq.symm
      _ = _ := by
        rw [show K = 1 - Complex.I • Y by rfl]
        simp only [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
          sub_mul, one_mul, Matrix.smul_mul, neg_smul]
        abel
  have hAdj : Lᴴ = K := by
    simp [L, K, hY, Matrix.conjTranspose_smul, sub_eq_add_neg, neg_smul]
  have hRR : Rᴴ * R = (1 + Y * Y)⁻¹ := by
    have hRL : R * L = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det L).mp hL)
    symm
    apply Matrix.inv_eq_right_inv
    rw [← hLK, Matrix.mul_assoc L, ← Matrix.mul_assoc K,
      ← hAdj, ← Matrix.conjTranspose_mul, hRL, Matrix.conjTranspose_one, one_mul, hLR]
  have hGram : Cᴴ * C = Rᴴ * (1 - Y * Y) * R := by
    simp only [C, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      RCLike.star_def, Complex.conj_I]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc X, hXX]
    simp only [Matrix.mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hNorm : 1 + Cᴴ * C = (2 : ℂ) • (1 + Y * Y)⁻¹ := by
    have hCross : Rᴴ * (1 + Y * Y) * R = 1 := by
      rw [← hKL, ← hAdj, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hLR,
        Matrix.conjTranspose_one, one_mul, hLR]
    calc
      _ = Rᴴ * (1 + Y * Y) * R + Rᴴ * (1 - Y * Y) * R := by rw [hCross, hGram]
      _ = (2 : ℂ) • (Rᴴ * R) := by
        simp only [add_mul, mul_add, mul_one, sub_mul, mul_sub]
        module
      _ = _ := by rw [hRR]
  refine ⟨hL,hRec,hPublic,?_⟩
  change (Matrix.fromRows (1 : Matrix A A ℂ) C)ᴴ * Matrix.fromRows 1 C = _
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows,
    Matrix.conjTranspose_one, one_mul]
  exact hNorm

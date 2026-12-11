-- Prove2me | solution 1 for FermiTrotter.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T13:30:33.398814+00:00
-- url     : https://prove2.me/submissions/768f5e9a-bf8c-4004-af39-8c36ae7b0d9a

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic

open scoped Matrix ComplexOrder

theorem solution {ι m : Type} [Fintype ι] [Fintype m] [DecidableEq m]
    (B C : ι → Matrix m m ℂ) :
    ((∑ j, ∑ k, (B j)ᴴ * (C k)ᴴ * C j * B k) +
        ∑ j, ∑ k, (B j)ᴴ * (C k)ᴴ * C k * B j).PosSemidef ∧
    ((∑ j, ∑ k, (B j)ᴴ * (C k)ᴴ * C k * B j) -
        ∑ j, ∑ k, (B j)ᴴ * (C k)ᴴ * C j * B k).PosSemidef := by
  let A (j k : ι) := C k * B j
  let D := ∑ j, ∑ k, (A j k)ᴴ * A j k
  let X := ∑ j, ∑ k, (A j k)ᴴ * A k j
  have swapDiagonal : (∑ j, ∑ k, (A k j)ᴴ * A k j) = D := by
    exact Finset.sum_comm
  have swapCross : (∑ j, ∑ k, (A k j)ᴴ * A j k) = X := by
    exact Finset.sum_comm
  have gramSum (F : ι → ι → Matrix m m ℂ) :
      (∑ j, ∑ k, (F j k)ᴴ * F j k).PosSemidef :=
    Matrix.posSemidef_sum _ fun j _ =>
      Matrix.posSemidef_sum _ fun k _ => Matrix.posSemidef_conjTranspose_mul_self (F j k)
  have fromDouble {M : Matrix m m ℂ} (h : (M + M).PosSemidef) : M.PosSemidef := by
    have hHalf := h.smul (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    rwa [← two_smul ℝ M, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hHalf
  have plus : (X + D).PosSemidef := by
    apply fromDouble
    convert gramSum (fun j k => A j k + A k j) using 1
    simp only [Matrix.conjTranspose_add, add_mul, mul_add, Finset.sum_add_distrib,
      swapDiagonal, swapCross]
    change (X + D) + (X + D) = (D + X) + (X + D)
    abel
  have minus : (D - X).PosSemidef := by
    apply fromDouble
    convert gramSum (fun j k => A j k - A k j) using 1
    simp only [Matrix.conjTranspose_sub, sub_mul, mul_sub, Finset.sum_sub_distrib,
      swapDiagonal, swapCross]
    change (D - X) + (D - X) = (D - X) - (X - D)
    abel
  simpa only [D, X, A, Matrix.conjTranspose_mul, mul_assoc] using And.intro plus minus

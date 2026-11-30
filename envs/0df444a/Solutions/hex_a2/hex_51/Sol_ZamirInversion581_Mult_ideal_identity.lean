-- Prove2me | solution 1 for ZamirInversion581.Mult.ideal_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:36:48.825611+00:00
-- url     : https://prove2.me/submissions/2296af36-bd4a-431e-b7e8-1bb91d82077a

import Mathlib
import Definitions.hex_ea.hex_8a.Def_ZamirInversion581_Mult_Inverter
import Definitions.hex_04.hex_88.Def_ZamirInversion581_Mult_SchurExecution

set_option autoImplicit false

open ZamirInversion581.Mult Matrix

namespace ZamirInversion581.Mult.F22

variable {F : Type*} {n : ℕ}

def blkE (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

lemma blkE_symm_castLE (i : Fin n) :
    (blkE n).symm (Fin.castLE (by omega) i) = Sum.inl i := by
  apply (blkE n).injective
  simp only [Equiv.apply_symm_apply]
  ext; simp [blkE]

lemma upperLeft_reindex (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) :
    upperLeft (Matrix.reindex (blkE n) (blkE n) M) = M.toBlocks₁₁ := by
  ext i j
  simp [upperLeft, Matrix.toBlocks₁₁, blkE_symm_castLE]

variable [Field F]

lemma blockMat_inv (A B C D : Matrix (Fin n) (Fin n) F) :
    (blockMat A B C D)⁻¹ = Matrix.reindex (blkE n) (blkE n) (Matrix.fromBlocks A B C D)⁻¹ := by
  show (Matrix.reindex (blkE n) (blkE n) (Matrix.fromBlocks A B C D))⁻¹ = _
  rw [Matrix.inv_reindex]

lemma schur_upperLeft (A B C R : Matrix (Fin n) (Fin n) F) (hR : IsUnit R)
    (hS : IsUnit (A - B * R * C)) :
    upperLeft (blockMat A B C R⁻¹)⁻¹ = (A - B * R * C)⁻¹ := by
  have hRd : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).1 hR
  have hSd : IsUnit (A - B * R * C).det := (Matrix.isUnit_iff_isUnit_det _).1 hS
  set S := A - B * R * C with hSdef
  have hRR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hRd
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSd
  set X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F :=
    Matrix.fromBlocks S⁻¹ (-(S⁻¹ * B * R)) (-(R * C * S⁻¹)) (R + R * C * S⁻¹ * B * R) with hX
  have hmul : Matrix.fromBlocks A B C R⁻¹ * X = 1 := by
    rw [hX, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    have e1 : A * S⁻¹ + B * -(R * C * S⁻¹) = 1 := by
      rw [← hSS, hSdef]; noncomm_ring
    have e2 : A * -(S⁻¹ * B * R) + B * (R + R * C * S⁻¹ * B * R) = 0 := by
      have : A * -(S⁻¹ * B * R) + B * (R + R * C * S⁻¹ * B * R)
          = -((A - B * R * C) * S⁻¹) * (B * R) + B * R := by noncomm_ring
      rw [this, ← hSdef, hSS]; noncomm_ring
    have e3 : C * S⁻¹ + R⁻¹ * -(R * C * S⁻¹) = 0 := by
      have : C * S⁻¹ + R⁻¹ * -(R * C * S⁻¹) = C * S⁻¹ - (R⁻¹ * R) * C * S⁻¹ := by noncomm_ring
      rw [this, hRR]; noncomm_ring
    have e4 : C * -(S⁻¹ * B * R) + R⁻¹ * (R + R * C * S⁻¹ * B * R) = 1 := by
      have : C * -(S⁻¹ * B * R) + R⁻¹ * (R + R * C * S⁻¹ * B * R)
          = R⁻¹ * R + ((R⁻¹ * R) * C * S⁻¹ * B * R - C * S⁻¹ * B * R) := by noncomm_ring
      rw [this, hRR]; noncomm_ring
    rw [e1, e2, e3, e4]
  have hinv : (Matrix.fromBlocks A B C R⁻¹)⁻¹ = X := Matrix.inv_eq_right_inv hmul
  rw [blockMat_inv, upperLeft_reindex, hinv, hX, Matrix.toBlocks_fromBlocks₁₁]

end ZamirInversion581.Mult.F22

theorem solution {F : Type*} [Field F] {n : ℕ} (B C R A A' : Matrix (Fin n) (Fin n) F)
    (hE : EventE B C R A A') :
    upperLeft (idealM B C R A)⁻¹ = (schurS B C R A)⁻¹ ∧
    upperLeft (idealM' B C R A')⁻¹ = (schurS' B C R A')⁻¹ ∧
    A + A' - (upperLeft (idealM B C R A)⁻¹)⁻¹ - (upperLeft (idealM' B C R A')⁻¹)⁻¹ = B * C := by
  obtain ⟨hR, hR', hS, hS'⟩ := hE
  have h1 : upperLeft (idealM B C R A)⁻¹ = (schurS B C R A)⁻¹ :=
    ZamirInversion581.Mult.F22.schur_upperLeft A B C R hR hS
  have h2 : upperLeft (idealM' B C R A')⁻¹ = (schurS' B C R A')⁻¹ :=
    ZamirInversion581.Mult.F22.schur_upperLeft A' B C (1 - R) hR' hS'
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hS),
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hS')]
  simp only [schurS, schurS']
  noncomm_ring

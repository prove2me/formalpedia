-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Hgt.block_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:54:47.167886+00:00
-- url     : https://prove2.me/submissions/f12833bd-e5cc-4579-b143-488f8b4b18e6

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_b0.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Hgt
variable {n : ℕ}
variable {L : Type} [Field L]
namespace GlobalTheory.CompanionTheory.Jp.Hgt
theorem _root_.solution (g κ₂ : GL (Ix n) L) (dd : GL (Fin n) L)
    (h : dd.1 * g.1.submatrix Sum.inr id = κ₂.1.submatrix Sum.inr id) :
    ∃ a b, g = pM a dd⁻¹ b * κ₂ := by
  have key : ∀ M N : Matrix (GlobalTheory.CompanionTheory.Jp.Ix n) (GlobalTheory.CompanionTheory.Jp.Ix n) L,
      (M * N).submatrix Sum.inr id = M.submatrix Sum.inr id * N := by
    intro M N
    ext i j
    first
    | rfl
    | simp [Matrix.mul_apply]
  obtain ⟨X, hX⟩ : ∃ X : GL (GlobalTheory.CompanionTheory.Jp.Ix n) L, X = g * κ₂⁻¹ := ⟨_, rfl⟩
  have hbot : X.1.submatrix Sum.inr id =
      (dd⁻¹).1 * (1 : Matrix (GlobalTheory.CompanionTheory.Jp.Ix n) (GlobalTheory.CompanionTheory.Jp.Ix n) L).submatrix Sum.inr id := by
    calc X.1.submatrix Sum.inr id = g.1.submatrix Sum.inr id * (κ₂⁻¹).1 := by
          rw [hX, Units.val_mul, key]
      _ = (dd⁻¹).1 * (dd.1 * g.1.submatrix Sum.inr id) * (κ₂⁻¹).1 := by
          rw [← Matrix.mul_assoc (dd⁻¹).1, Units.inv_mul, Matrix.one_mul]
      _ = (dd⁻¹).1 * (κ₂.1 * (κ₂⁻¹).1).submatrix Sum.inr id := by
          rw [h, key, Matrix.mul_assoc]
      _ = (dd⁻¹).1 * (1 : Matrix (GlobalTheory.CompanionTheory.Jp.Ix n) (GlobalTheory.CompanionTheory.Jp.Ix n) L).submatrix Sum.inr id := by
          rw [Units.mul_inv]
  have h21 : toBlocks₂₁ X.1 = 0 := by
    ext i j
    have hij := congrFun (congrFun hbot i) (Sum.inl j)
    show X.1 (Sum.inr i) (Sum.inl j) = 0
    rw [show X.1 (Sum.inr i) (Sum.inl j) = X.1.submatrix Sum.inr id i (Sum.inl j) from rfl, hij]
    simp [Matrix.mul_apply, Matrix.one_apply]
  have h22 : toBlocks₂₂ X.1 = (dd⁻¹).1 := by
    ext i j
    have hij := congrFun (congrFun hbot i) (Sum.inr j)
    show X.1 (Sum.inr i) (Sum.inr j) = (dd⁻¹).1 i j
    rw [show X.1 (Sum.inr i) (Sum.inr j) = X.1.submatrix Sum.inr id i (Sum.inr j) from rfl, hij]
    simp [Matrix.mul_apply, Matrix.one_apply]
  have hXeq : X.1 = fromBlocks (toBlocks₁₁ X.1) (toBlocks₁₂ X.1) 0 (dd⁻¹).1 := by
    rw [← h21, ← h22]
    exact (Matrix.fromBlocks_toBlocks X.1).symm
  have hdetX : X.1.det ≠ 0 := (Matrix.isUnits_det_units X).ne_zero
  have hdetA : (toBlocks₁₁ X.1).det ≠ 0 := by
    intro h0
    apply hdetX
    rw [hXeq, Matrix.det_fromBlocks_zero₂₁, h0, zero_mul]
  have hpar : GlobalTheory.CompanionTheory.Jp.pM (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdetA) dd⁻¹
      (toBlocks₁₂ X.1) = X := Units.ext hXeq.symm
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdetA, toBlocks₁₂ X.1, ?_⟩
  rw [hpar, hX, inv_mul_cancel_right]
end GlobalTheory.CompanionTheory.Jp.Hgt

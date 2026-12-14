-- Prove2me | solution 1 for PTCommutant.OperatorBasis.eq_86_V
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:46:27.65275+00:00
-- url     : https://prove2.me/submissions/7a8f058e-8f2b-4012-97ec-2457b7141973

import Mathlib
import Definitions.hex_46.hex_8c.Def_PTCommutant_OperatorBasis_Model

open PTCommutant.OperatorBasis
open QAlgorithms.Schur

theorem solution {m d : ℕ} (F : IrrepFamily m) (B : SchurBasis F d)
    (σ : Equiv.Perm (Fin m)) :
    tensorPermutation d m σ =
      ∑ α : F.ι, ∑ i : Fin (F.dim α), ∑ j : Fin (F.dim α),
        ((F.rep α σ i j : ℝ) : ℂ) • EOp B α i j := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext_on_range B.complete
  rintro ⟨β, s, k⟩
  simp only [Matrix.toLin'_apply]
  rw [B.equivariant β s k σ]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, EOp, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  rw [Finset.sum_eq_single β]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single s]
      · simp [B.orth_same]
      · intro r _ hr
        simp [B.orth_same, hr]
      · simp
    · intro j _ hj
      have : ∀ r, star (B.vec β r j) ⬝ᵥ B.vec β s k = 0 := by
        intro r
        simp [B.orth_same, hj]
      simp [this]
    · simp
  · intro α _ hα
    have : ∀ r j, star (B.vec α r j) ⬝ᵥ B.vec β s k = 0 := by
      intro r j
      exact B.orth_diff α β hα r j s k
    simp [this]
  · simp

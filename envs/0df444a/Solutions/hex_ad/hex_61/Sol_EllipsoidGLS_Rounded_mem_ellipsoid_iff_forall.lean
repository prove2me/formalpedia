-- Prove2me | solution 1 for EllipsoidGLS.Rounded.mem_ellipsoid_iff_forall
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:05:29.400502+00:00
-- url     : https://prove2.me/submissions/6949dae0-5dc3-4206-949f-c38a276a4801

import Mathlib
import Definitions.hex_a5.hex_93.Def_LinearOptimization_Ellipsoid
import Definitions.hex_6e.hex_ae.Def_EllipsoidGLS_Rounded_Basic
import Definitions.hex_7d.hex_cd.Def_EllipsoidGLS_Rounded_Run

open Matrix

theorem vol_psd_cs {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosSemidef)
    (u w : Fin n → ℝ) :
    (u ⬝ᵥ P *ᵥ w) ^ 2 ≤ (u ⬝ᵥ P *ᵥ u) * (w ⬝ᵥ P *ᵥ w) := by
  have hT : Pᵀ = P := by
    have := hP.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hsym : w ⬝ᵥ P *ᵥ u = u ⬝ᵥ P *ᵥ w := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hT]
  have h : ∀ t : ℝ, 0 ≤ (w ⬝ᵥ P *ᵥ w) * (t * t) + (2 * (u ⬝ᵥ P *ᵥ w)) * t
      + (u ⬝ᵥ P *ᵥ u) := by
    intro t
    have := hP.dotProduct_mulVec_nonneg (u + t • w)
    simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    rw [hsym] at this
    linarith [this, show t * (u ⬝ᵥ P *ᵥ w + t * w ⬝ᵥ P *ᵥ w)
      = t * (u ⬝ᵥ P *ᵥ w) + (w ⬝ᵥ P *ᵥ w) * (t * t) by ring]
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

theorem solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (z x : Fin n → ℝ) :
    x ∈ LinearOptimization.ellipsoid z A ↔
      ∀ v : Fin n → ℝ, (v ⬝ᵥ (x - z)) ^ 2 ≤ v ⬝ᵥ A.mulVec v := by
  show (x - z) ⬝ᵥ A⁻¹ *ᵥ (x - z) ≤ 1 ↔ _
  set w := x - z
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hAw : A *ᵥ (A⁻¹ *ᵥ w) = w := by rw [mulVec_mulVec, hAB, one_mulVec]
  have hyy : (A⁻¹ *ᵥ w) ⬝ᵥ A *ᵥ (A⁻¹ *ᵥ w) = w ⬝ᵥ A⁻¹ *ᵥ w := by
    rw [hAw, dotProduct_comm]
  constructor
  · intro hw v
    have hcs := vol_psd_cs A hA.posSemidef v (A⁻¹ *ᵥ w)
    rw [hAw] at hcs
    have hc : (A⁻¹ *ᵥ w) ⬝ᵥ w = w ⬝ᵥ A⁻¹ *ᵥ w := dotProduct_comm _ _
    rw [hc] at hcs
    have h0 : 0 ≤ v ⬝ᵥ A *ᵥ v := by
      simpa [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg v
    nlinarith
  · intro h
    have h1 := h (A⁻¹ *ᵥ w)
    rw [hyy] at h1
    have hc : (A⁻¹ *ᵥ w) ⬝ᵥ w = w ⬝ᵥ A⁻¹ *ᵥ w := dotProduct_comm _ _
    rw [hc] at h1
    nlinarith

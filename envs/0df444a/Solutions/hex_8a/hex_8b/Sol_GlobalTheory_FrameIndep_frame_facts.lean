-- Prove2me | solution 1 for GlobalTheory.FrameIndep.frame_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:44:10.284529+00:00
-- url     : https://prove2.me/submissions/658b6728-abbd-442e-a461-3a8eb58d832c

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
import Theorems.hex_a7.hex_b7.Thm_GlobalTheory_FrameIndep_cj_mul
import Theorems.hex_f9.hex_fa.Thm_GlobalTheory_FrameIndep_gram_eq
import Theorems.hex_48.hex_06.Thm_GlobalTheory_FrameIndep_sgnMat_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameIndep
open NumberField MeasureTheory Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.FrameIndep
theorem _root_.solution {E : Type} [Field E] {r p : ℕ} (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E)
    (M : Matrix (Fin r) (Fin r) ℂ) (h : gram τ G M = sgnMat r p) :
    M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 ∧ (M⁻¹)ᵀ * sgnMat r p * cj (M⁻¹) = G.map τ := by
  rw [gram_eq] at h
  have h1 : Mᵀ * (G.map τ * cj M * sgnMat r p) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, sgnMat_mul]
  have hu : IsUnit M.det := by
    have := Matrix.isUnit_det_of_right_inverse h1
    rwa [Matrix.det_transpose] at this
  have hMi : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hiM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ hu
  refine ⟨hMi, hiM, ?_⟩
  have c1 : (M⁻¹)ᵀ * Mᵀ = 1 := by rw [← Matrix.transpose_mul, hMi, Matrix.transpose_one]
  have c2 : cj M * cj (M⁻¹) = 1 := by rw [← cj_mul, hMi]; simp
  rw [← h]
  calc (M⁻¹)ᵀ * (Mᵀ * G.map τ * cj M) * cj M⁻¹ = ((M⁻¹)ᵀ * Mᵀ) * G.map τ * (cj M * cj M⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = G.map τ := by rw [c1, c2, Matrix.one_mul, Matrix.mul_one]
end GlobalTheory.FrameIndep

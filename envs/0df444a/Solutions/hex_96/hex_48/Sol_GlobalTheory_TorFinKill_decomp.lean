-- Prove2me | solution 1 for GlobalTheory.TorFinKill.decomp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:19:17.690071+00:00
-- url     : https://prove2.me/submissions/1bc51be8-58d4-44fb-a1bd-12cb2fa830a5

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_d6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilradicalAdjointExpStableStatement
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightDerivativeNilRadicalInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TorFinKill
variable {n : ℕ} {G : Type} [Group G]
theorem solution {J : Matrix (Fin n) (Fin n) ℂ} (hJh : Jᴴ = J) (hJ : IsUnit J.det) (Y : Matrix (Fin n) (Fin n) ℂ) :
    IsSkew J ((1/2 : ℂ) • (Y - J⁻¹ * Yᴴ * J)) ∧ IsSkew J ((-Complex.I/2) • (Y + J⁻¹ * Yᴴ * J)) ∧
      Y = (1/2 : ℂ) • (Y - J⁻¹ * Yᴴ * J) + Complex.I • ((-Complex.I/2) • (Y + J⁻¹ * Yᴴ * J)) := by
  have hA : (J⁻¹ * Yᴴ * J)ᴴ * J = J * Y := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_nonsing_inv, conjTranspose_conjTranspose, hJh,
      mul_assoc, mul_assoc, nonsing_inv_mul _ hJ, mul_one]
  have hB : J * (J⁻¹ * Yᴴ * J) = Yᴴ * J := by
    rw [← mul_assoc, ← mul_assoc, mul_nonsing_inv _ hJ, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · unfold IsSkew
    rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, conjTranspose_sub, sub_mul, mul_sub, hA, hB]
    have : star (1/2 : ℂ) = 1/2 := by simp
    rw [this]
    module
  · unfold IsSkew
    rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, conjTranspose_add, add_mul, mul_add, hA, hB]
    have : star (-Complex.I/2 : ℂ) = Complex.I/2 := by simp
    rw [this]
    module
  · rw [smul_smul, show Complex.I * (-Complex.I/2) = 1/2 by linear_combination (-1/2 : ℂ) * Complex.I_sq]
    module

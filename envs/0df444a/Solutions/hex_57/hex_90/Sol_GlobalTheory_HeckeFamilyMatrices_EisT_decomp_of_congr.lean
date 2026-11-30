-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.EisT.decomp_of_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:23:39.088563+00:00
-- url     : https://prove2.me/submissions/bc5ab1f7-c5b9-4955-9f59-bba3d18b540e

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_56.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitModularFormStatement
import Definitions.hex_25.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSlashValueAtInfty
import Theorems.hex_60.hex_1c.Thm_GlobalTheory_HeckeFamilyMatrices_EisT_decomp_of_congr_one
import Theorems.hex_31.hex_59.Thm_GlobalTheory_HeckeFamilyMatrices_EisT_dvd_col_mul
import Theorems.hex_a2.hex_65.Thm_GlobalTheory_HeckeFamilyMatrices_EisT_dvd_col_SL_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane Filter Topology
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.EisT
open Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped Pointwise
namespace GlobalTheory.HeckeFamilyMatrices.EisT
theorem _root_.solution : ∀ (M q : ℕ) (P : SL(2, ℤ)) (A : Matrix (Fin 2) (Fin 2) ℤ), 0 < M → q.Prime → (M : ℤ) ∣ (q : ℤ) - 1 → A.det = q →
  (∀ i j, (M : ℤ) ∣ A i j - mat P i j) → ∃ e : SL(2, ℤ), e ∈ CongruenceSubgroup.Gamma M ∧ ∃ b : ℤ,
    A = mat P * mat e * (if (q : ℤ) ∣ A 0 0 ∧ (q : ℤ) ∣ A 1 0 then !![(q : ℤ), b; 0, 1] else !![1, b; 0, (q : ℤ)]) := by
  intro M q P A _ hq hqM hdet hA
  have hPP : mat P⁻¹ * mat P = 1 := by
    rw [mat, mat, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hPP' : mat P * mat P⁻¹ = 1 := by
    rw [mat, mat, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have h := dvd_col_mul M (mat P⁻¹) (A - mat P) ⟨hA 0 0, hA 1 0⟩
  rw [Matrix.mul_sub, hPP] at h
  obtain ⟨e, he, b, hb⟩ := decomp_of_congr_one M q (mat P⁻¹ * A) hq hqM
    (by rw [Matrix.det_mul, hdet, (P⁻¹).2, one_mul]) (by simpa using h.1) (by simpa using h.2)
  refine ⟨e, he, b, ?_⟩
  simp only [dvd_col_SL_mul] at hb
  rw [Matrix.mul_assoc, ← hb, ← Matrix.mul_assoc, hPP', Matrix.one_mul]
end GlobalTheory.HeckeFamilyMatrices.EisT

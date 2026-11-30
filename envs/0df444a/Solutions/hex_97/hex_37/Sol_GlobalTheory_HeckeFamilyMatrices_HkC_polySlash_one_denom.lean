-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.HkC.polySlash_one_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:24:28.173818+00:00
-- url     : https://prove2.me/submissions/d773311f-d7b6-483b-9bf4-5eb02824bfd9

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj
import Theorems.hex_d8.hex_ea.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_polySlash_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.HkC
namespace GlobalTheory.HeckeFamilyMatrices.HkC
theorem _root_.solution (g h : Matrix (Fin 2) (Fin 2) ℤ) : slP 1 h (lB g) = lB (g * h) := by
  have c0 : (lB g).coeff 0 = ((g 1 1 : ℤ) : ℂ) := by rw [lB, coeff_add, coeff_C_mul_X, coeff_C]; simp
  have c1 : (lB g).coeff 1 = ((g 1 0 : ℤ) : ℂ) := by rw [lB, coeff_add, coeff_C_mul_X, coeff_C]; simp
  rw [polySlash_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, c0, c1]
  simp only [lA, lB, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  simp only [C_add, C_mul]
  ring
end GlobalTheory.HeckeFamilyMatrices.HkC

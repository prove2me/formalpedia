-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.EisT.dvd_col_SL_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:14:18.037668+00:00
-- url     : https://prove2.me/submissions/0ed5e980-fb26-4e41-a875-921675bf517b

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_56.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitModularFormStatement
import Definitions.hex_25.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSlashValueAtInfty
import Theorems.hex_31.hex_59.Thm_GlobalTheory_HeckeFamilyMatrices_EisT_dvd_col_mul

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
theorem _root_.solution (n : ℤ) (P : SL(2, ℤ)) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    (n ∣ (mat P * A) 0 0 ∧ n ∣ (mat P * A) 1 0) ↔ (n ∣ A 0 0 ∧ n ∣ A 1 0) := by
  refine ⟨fun h => ?_, dvd_col_mul n _ _⟩
  have := dvd_col_mul n (mat P⁻¹) _ h
  rwa [← Matrix.mul_assoc, mat, mat, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul] at this
end GlobalTheory.HeckeFamilyMatrices.EisT

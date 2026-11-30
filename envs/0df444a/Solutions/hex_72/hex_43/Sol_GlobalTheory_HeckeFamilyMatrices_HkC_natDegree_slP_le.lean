-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.HkC.natDegree_slP_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:23:29.850577+00:00
-- url     : https://prove2.me/submissions/86ae28f8-14df-43ee-95bc-64d8d7ab4c10

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj
import Theorems.hex_d8.hex_ea.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_polySlash_apply
import Theorems.hex_f3.hex_eb.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_natDegree_lA
import Theorems.hex_ed.hex_5d.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_natDegree_lB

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
theorem _root_.solution (w : ℕ) (g : Matrix (Fin 2) (Fin 2) ℤ) (p : ℂ[X]) : (slP w g p).natDegree ≤ w := by
  rw [polySlash_apply]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hi' : i ≤ w := by simp at hi; omega
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_mul_le.trans ?_
  have h1 := natDegree_pow_le_of_le i (natDegree_lA g)
  have h2 := natDegree_pow_le_of_le (w - i) (natDegree_lB g)
  omega
end GlobalTheory.HeckeFamilyMatrices.HkC

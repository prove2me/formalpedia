-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.HkC.polySlash_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:42:13.2934+00:00
-- url     : https://prove2.me/submissions/e860251f-2fc2-4123-9dd9-247fc64f2d89

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj
import Theorems.hex_d8.hex_ea.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_polySlash_apply
import Theorems.hex_37.hex_03.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_polySlash_mul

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
theorem _root_.solution (h : Matrix (Fin 2) (Fin 2) ℤ) (m : ℕ) (q : ℂ[X]) (hq : q.natDegree ≤ m) :
    ∀ k : ℕ, slP (m * k) h (q ^ k) = (slP m h q) ^ k := by
  intro k
  induction k with
  | zero => simp [polySlash_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.mul_succ,
      polySlash_mul h (m * k) m (q ^ k) q ((natDegree_pow_le_of_le k hq).trans (le_of_eq (mul_comm _ _))) hq, ih]
end GlobalTheory.HeckeFamilyMatrices.HkC

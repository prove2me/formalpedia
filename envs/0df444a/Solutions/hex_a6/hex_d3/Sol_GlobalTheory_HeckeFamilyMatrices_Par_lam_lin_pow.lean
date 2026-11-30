-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.Par.lam_lin_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:13:17.892453+00:00
-- url     : https://prove2.me/submissions/ce995dc9-0250-498b-9b78-94a3879c2f17

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_89.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEqStatement
import Definitions.hex_dc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariablesStatement
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspidalOfEichlerPeriodSubConjMemCoboundaries
import Theorems.hex_3a.hex_c4.Thm_GlobalTheory_HeckeFamilyMatrices_Par_lam_apply
import Theorems.hex_67.hex_f3.Thm_GlobalTheory_HeckeFamilyMatrices_Par_lam_mul
import Theorems.hex_09.hex_f4.Thm_GlobalTheory_HeckeFamilyMatrices_Par_natDegree_lin_pow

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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.Par
namespace GlobalTheory.HeckeFamilyMatrices.Par
theorem _root_.solution (a b x y : ℂ) (i : ℕ) : lam i x y ((C a * X + C b) ^ i) = (a * x + b * y) ^ i := by
  induction i with
  | zero => simp [lam_apply]
  | succ i ih =>
    rw [pow_succ, lam_mul i 1 x y _ _ (natDegree_lin_pow a b i) natDegree_linear_le, ih, pow_succ]
    congr 1
    simp [lam_apply, Finset.sum_range_succ, coeff_X, coeff_C]
    ring
end GlobalTheory.HeckeFamilyMatrices.Par

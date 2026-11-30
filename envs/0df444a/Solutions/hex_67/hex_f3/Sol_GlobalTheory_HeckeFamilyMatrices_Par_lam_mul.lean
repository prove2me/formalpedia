-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.Par.lam_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:07:15.790459+00:00
-- url     : https://prove2.me/submissions/9b7ea5ab-dc0a-4909-a3f0-bb4fc8a7e7a2

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_89.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEqStatement
import Definitions.hex_dc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariablesStatement
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspidalOfEichlerPeriodSubConjMemCoboundaries
import Theorems.hex_f0.hex_11.Thm_GlobalTheory_HeckeFamilyMatrices_Par_lam_eq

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
theorem _root_.solution (m n : ℕ) (x y : ℂ) (p q : ℂ[X]) (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    lam (m + n) x y (p * q) = lam m x y p * lam n x y q := by
  simp only [lam_eq, homogenize_mul p q hp hq, map_mul]
end GlobalTheory.HeckeFamilyMatrices.Par

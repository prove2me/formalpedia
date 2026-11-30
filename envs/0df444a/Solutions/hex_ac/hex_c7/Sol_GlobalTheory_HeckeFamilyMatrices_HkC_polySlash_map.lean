-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.HkC.polySlash_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:25:22.074061+00:00
-- url     : https://prove2.me/submissions/7139e4ab-2302-4fe1-a31b-6293ce8def03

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
theorem _root_.solution (w : ℕ) (g : Matrix (Fin 2) (Fin 2) ℤ) (q : ℂ[X]) :
    (slP w g q).map (starRingEnd ℂ) = slP w g (q.map (starRingEnd ℂ)) := by
  rw [polySlash_apply, polySlash_apply]
  simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, lA, lB, coeff_map]
end GlobalTheory.HeckeFamilyMatrices.HkC

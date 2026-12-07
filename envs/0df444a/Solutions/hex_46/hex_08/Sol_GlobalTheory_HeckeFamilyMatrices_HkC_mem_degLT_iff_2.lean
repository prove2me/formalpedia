-- Prove2me | solution 2 for GlobalTheory.HeckeFamilyMatrices.HkC.mem_degLT_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:26:51.902426+00:00
-- url     : https://prove2.me/submissions/0d571090-ca8c-4ef1-a9ff-d2cd181de03b

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj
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
theorem solution {w : ℕ} {p : ℂ[X]} : p ∈ degreeLT ℂ (w + 1) ↔ p.natDegree ≤ w := by 
  rw [Polynomial.mem_degreeLT]
  by_cases hp : p = 0
  · simp [hp]
  · rw [Polynomial.degree_eq_natDegree hp]
    norm_cast
    omega

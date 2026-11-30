-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.HkC.mem_degLT_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:14:22.42456+00:00
-- url     : https://prove2.me/submissions/d7c24bfa-f917-408b-ad44-67e897f76beb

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
namespace GlobalTheory.HeckeFamilyMatrices.HkC
theorem _root_.solution {w : ℕ} {p : ℂ[X]} : p ∈ degreeLT ℂ (w + 1) ↔ p.natDegree ≤ w := by
  rw [mem_degreeLT]
  by_cases hp : p = 0
  · subst hp; simp
  · rw [degree_eq_natDegree hp]; norm_cast; omega
end GlobalTheory.HeckeFamilyMatrices.HkC

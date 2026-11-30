-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CosetReps.mat_slMk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:11:04.478129+00:00
-- url     : https://prove2.me/submissions/9dd3a50d-8f1a-42f4-b704-cc6965f5a453

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel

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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix
namespace GlobalTheory.HeckeFamilyMatrices.CosetReps
theorem _root_.solution (a b c d : ℤ) (h : a * d - b * c = 1) : mat (slMk a b c d h) = !![a, b; c, d] := rfl
end GlobalTheory.HeckeFamilyMatrices.CosetReps

-- Prove2me | solution 1 for GlobalTheory.frobCmp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:13:48.673823+00:00
-- url     : https://prove2.me/submissions/028fbe40-f9d7-4948-9051-309d3789a457

import Mathlib
import Definitions.hex_cf.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusStrictLowerComparisonNearIdentity
import Theorems.hex_6a.hex_02.Thm_GlobalTheory_frobCmp_normSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix Matrix.Norms.Frobenius
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℂ)
    (h : ∀ i j, ‖A i j‖ ≤ ‖B i j‖) : ‖A‖ ≤ ‖B‖ := by
  have hsq : ‖A‖ ^ 2 ≤ ‖B‖ ^ 2 := by
    rw [frobCmp_normSq, frobCmp_normSq]
    gcongr with i _ j _
    exact h i j
  nlinarith [norm_nonneg A, norm_nonneg B]
end GlobalTheory

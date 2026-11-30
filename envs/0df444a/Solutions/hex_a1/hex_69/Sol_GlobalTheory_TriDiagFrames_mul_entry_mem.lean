-- Prove2me | solution 1 for GlobalTheory.TriDiagFrames.mul_entry_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:25:10.425739+00:00
-- url     : https://prove2.me/submissions/2f2bb5cb-4e8a-4319-93fe-25eabb31e236

import Mathlib
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockTriangularIntegralGramUnitDet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.TriDiagFrames
variable {K : Type} [Field K]
namespace GlobalTheory.TriDiagFrames
theorem _root_.solution {N : ℕ} (O : ValuationSubring K) (A B : Matrix (Fin N) (Fin N) K)
    (hA : ∀ i j, A i j ∈ O) (hB : ∀ i j, B i j ∈ O) (i j : Fin N) : (A * B) i j ∈ O := by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ => mul_mem (hA i k) (hB k j)
end GlobalTheory.TriDiagFrames

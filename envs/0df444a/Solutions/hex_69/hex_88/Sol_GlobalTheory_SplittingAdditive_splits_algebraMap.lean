-- Prove2me | solution 1 for GlobalTheory.SplittingAdditive.splits_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:07:21.995367+00:00
-- url     : https://prove2.me/submissions/c154fb8e-7daa-4083-8c84-4be9b8561e76

import Mathlib
import Definitions.hex_00.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitsAlgebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SplittingAdditive
open BigOperators
namespace GlobalTheory.SplittingAdditive
theorem _root_.solution {G : Type} [Mul G] (A : Subalgebra ℂ (G → ℂ)) (r : ℂ) :
    Splits A (algebraMap ℂ (G → ℂ) r) := by
  refine ⟨1, fun _ => algebraMap ℂ (G → ℂ) r, fun _ => 1, ?_, ?_⟩
  · intro _
    exact ⟨A.algebraMap_mem r, A.one_mem⟩
  · intro x k
    simp
end GlobalTheory.SplittingAdditive

-- Prove2me | solution 1 for GlobalTheory.SchwartzWeakSeq.finiteDimensional_multilinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:46:03.029853+00:00
-- url     : https://prove2.me/submissions/396b4b3c-4e06-4277-86e2-bbc701ab7ee6

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_31.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakBoundedSchwartzTendsto

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory
open GlobalTheory.SchwartzWeakSeq
namespace GlobalTheory.SchwartzWeakSeq
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (n : ℕ) :
    FiniteDimensional ℂ (ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℂ) := by
  have h1 : Module.Finite ℝ (MultilinearMap ℝ (fun _ : Fin n => V) ℂ) := inferInstance
  have h2 : Module.Finite ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℂ) :=
    Module.Finite.of_injective
      (ContinuousMultilinearMap.toMultilinearMapLinear (R' := ℝ))
      ContinuousMultilinearMap.toMultilinearMap_injective
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ _
end GlobalTheory.SchwartzWeakSeq

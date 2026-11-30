-- Prove2me | solution 1 for GlobalTheory.T.pluriharmonic_periodic_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:39:16.398367+00:00
-- url     : https://prove2.me/submissions/a041ee42-24e0-4f0c-b910-0c6b30a68cd4

import Mathlib
import Definitions.hex_83.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicPeriodicConstant
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_ba.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicPeriodicConstantStatement
import Theorems.hex_28.hex_98.Thm_GlobalTheory_periodic_const_of_holomorphic_differential


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (f : V → ℝ) (K Λ : Set V), ContDiff ℝ 1 f → (∀ a : V, Differentiable ℂ (fun z => ((fderiv ℝ f z a : ℝ) : ℂ) - Complex.I * ((fderiv ℝ f z (Complex.I • a) : ℝ) : ℂ))) → IsCompact K → (∀ l ∈ Λ, ∀ z, f (z + l) = f z) → (∀ z, ∃ k ∈ K, ∃ l ∈ Λ, z = k + l) → ∀ z, f z = f 0 := by
  first | exact @GlobalTheory.periodic_const_of_holomorphic_differential | exact GlobalTheory.periodic_const_of_holomorphic_differential | (intros; apply GlobalTheory.periodic_const_of_holomorphic_differential <;> assumption)
end _root_.GlobalTheory.T

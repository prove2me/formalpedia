-- Prove2me | solution 1 for GlobalTheory.T.exists_reps_of_cosetRepresentativeTrace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:07:17.599932+00:00
-- url     : https://prove2.me/submissions/68a7eb9b-069e-4ae5-bdda-06b7d956c142

import Mathlib
import Definitions.hex_53.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfCosetRepresentativeTrace
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_08.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfCosetRepresentativeTraceStatement
import Theorems.hex_11.hex_14.Thm_GlobalTheory_AlmostEt_exists_reps_of_cosetTrace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] (G : Type) [Group G] [MulSemiringAction G L] (U : Subgroup G) [Fintype (G ⧸ U)] (S : Finset L), (∀ s ∈ S, s ∈ Fix L U) → ∀ y₀ ∈ Fix L U, ∃ (y : L) (D E : Finset G), y = ∑ d ∈ D, d • y₀ ∧ (∀ h : G, ∃! g, g ∈ E ∧ h • y = g • y ∧ ∀ s ∈ S, h • s = g • s) ∧ ∑ g ∈ E, g • y = cosetTrace U y₀ := by
  first | exact @GlobalTheory.AlmostEt.exists_reps_of_cosetTrace | exact GlobalTheory.AlmostEt.exists_reps_of_cosetTrace | (intros; apply GlobalTheory.AlmostEt.exists_reps_of_cosetTrace <;> assumption)
end _root_.GlobalTheory.T

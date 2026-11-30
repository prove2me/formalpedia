-- Prove2me | solution 1 for GlobalTheory.T.ring_homs_linearly_independent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:40:32.931258+00:00
-- url     : https://prove2.me/submissions/7f860ad4-b51f-49bf-816e-83b567a19aac

import Mathlib
import Definitions.hex_f3.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsLinearlyIndependent
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_34.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomsLinearlyIndependentStatement
import Theorems.hex_66.hex_89.Thm_GlobalTheory_ringHom_independent_via_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (Λ : Type) [CommRing Λ], Function.Injective (algebraMap O C) → ∀ (S : Finset (Λ →+* O)) (c : (Λ →+* O) → C), (∀ a : Λ, ∑ σ ∈ S, c σ * algebraMap O C (σ a) = 0) → ∀ σ ∈ S, c σ = 0 := by
  first | exact @GlobalTheory.ringHom_independent_via_algebraMap | exact GlobalTheory.ringHom_independent_via_algebraMap | (intros; apply GlobalTheory.ringHom_independent_via_algebraMap <;> assumption)
end _root_.GlobalTheory.T

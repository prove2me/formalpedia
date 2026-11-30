-- Prove2me | solution 1 for GlobalTheory.T.exists_valuationSubring_extending_ringHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:18:34.448247+00:00
-- url     : https://prove2.me/submissions/6988a201-f18b-41fd-8a4c-5b7de9b11487

import Mathlib
import Definitions.hex_e2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValuationSubringExtendingRingHom
import Mathlib
import Definitions.hex_cd.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValuationSubringExtendingRingHomStatement
import Theorems.hex_77.hex_fe.Thm_GlobalTheory_ValExt_exists_valuationSubring_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (W Ω k : Type) [CommRing W] [Field Ω] [Field k] [IsAlgClosed k] (j : W →+* Ω), Function.Injective j → ∀ g : W →+* k, ∃ (U : ValuationSubring Ω) (hU : ∀ w, j w ∈ U) (h : U →+* k), ∀ w, h ⟨j w, hU w⟩ = g w := by
  first | exact @GlobalTheory.ValExt.exists_valuationSubring_ext | exact GlobalTheory.ValExt.exists_valuationSubring_ext | (intros; apply GlobalTheory.ValExt.exists_valuationSubring_ext <;> assumption)
end _root_.GlobalTheory.T

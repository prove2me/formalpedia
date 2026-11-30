-- Prove2me | solution 1 for GlobalTheory.span_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:08:05.802675+00:00
-- url     : https://prove2.me/submissions/2d670d42-95f6-4ef0-a3c4-8432602dfc92

import Mathlib
import Definitions.hex_d0.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreMore
import Definitions.hex_81.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpanIntersectionSubspace
import Theorems.hex_4b.hex_fa.Thm_GlobalTheory_span_inf_eq_of_span_eq_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (E : Submodule (𝓞 K) (Fin r → K)) (V : Submodule K (Fin r → K)), Submodule.span K (E : Set (Fin r → K)) = ⊤ → Submodule.span K ((E ⊓ V.restrictScalars (𝓞 K) : Submodule (𝓞 K) (Fin r → K)) : Set (Fin r → K)) = V :=
  fun K _ _ r E V hE => span_inf_eq_of_span_eq_top K r E V hE
end GlobalTheory

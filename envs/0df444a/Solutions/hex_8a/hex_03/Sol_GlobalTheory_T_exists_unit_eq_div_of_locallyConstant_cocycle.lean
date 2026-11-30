-- Prove2me | solution 1 for GlobalTheory.T.exists_unit_eq_div_of_locallyConstant_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:37:57.044917+00:00
-- url     : https://prove2.me/submissions/fb9ea250-2806-4b0a-aab0-b39c605f5727

import Mathlib
import Definitions.hex_d5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90LocallyConstantCocycle
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_cd.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90LocallyConstantCocycleStatement
import Theorems.hex_cf.hex_db.Thm_GlobalTheory_hilbert90_locallyConstant_cocycle


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (w : (Ω ≃ₐ[K] Ω) → Ωˣ),
  IsLocallyConstant w → (∀ g h, ((w (g * h) : Ωˣ) : Ω) = w g * g (w h)) → ∃ t : Ωˣ, ∀ g, ((w g : Ωˣ) : Ω) = g t / t := by
  first | exact @GlobalTheory.hilbert90_locallyConstant_cocycle | exact GlobalTheory.hilbert90_locallyConstant_cocycle | (intros; apply GlobalTheory.hilbert90_locallyConstant_cocycle <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 2 for GlobalTheory.T.fockHarmonics_sup_coinvariants_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:22:45.953375+00:00
-- url     : https://prove2.me/submissions/6e411b15-f08b-4f59-83dd-2506a41040dc

import Mathlib
import Definitions.hex_21.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsSupCoinvariantsEqTop
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_64.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsSupCoinvariantsEqTopStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P Q R S : ℕ) (x : ℂ), Submodule.span ℂ (harm2 P Q R S) ⊔ coinv P Q R S x = ⊤ := by
  first | exact @GlobalTheory.HoweR.span_harm2_sup_coinv_eq_univ | exact GlobalTheory.HoweR.span_harm2_sup_coinv_eq_univ | (intros; apply GlobalTheory.HoweR.span_harm2_sup_coinv_eq_univ <;> assumption)
end _root_.GlobalTheory.T

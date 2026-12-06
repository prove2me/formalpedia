-- Prove2me | solution 2 for GlobalTheory.T.fockSecondAction_quadraticIdentity_mod_coinvariants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:22:24.556748+00:00
-- url     : https://prove2.me/submissions/eb1a60be-fd4d-4f24-ac41-b8d64341701f

import Mathlib
import Definitions.hex_e3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockSecondActionQuadraticIdentityModCoinvariants
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_2c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockSecondActionQuadraticIdentityModCoinvariantsStatement
import Theorems.hex_b7.hex_4c.Thm_GlobalTheory_HoweR_SecondQuad_qop_mem_coinv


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
theorem _root_.solution : ∀ (P Q R S : ℕ) (x : ℂ), ∃ α β : ℂ, ∀ a b f, qop (units (fockAct2 P Q R S)) α β a b f ∈ coinv P Q R S x := by
  first | exact @GlobalTheory.HoweR.SecondQuad.qop_mem_coinv | exact GlobalTheory.HoweR.SecondQuad.qop_mem_coinv | (intros; apply GlobalTheory.HoweR.SecondQuad.qop_mem_coinv <;> assumption)
end _root_.GlobalTheory.T

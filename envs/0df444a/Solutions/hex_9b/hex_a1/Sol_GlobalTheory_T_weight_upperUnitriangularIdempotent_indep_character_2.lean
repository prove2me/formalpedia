-- Prove2me | solution 2 for GlobalTheory.T.weight_upperUnitriangularIdempotent_indep_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:13:35.774382+00:00
-- url     : https://prove2.me/submissions/ecce6087-4864-44c2-a3c7-c89b31f58c88

import Mathlib
import Definitions.hex_86.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightUpperUnitriangularIdempotentIndepCharacter
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_e5.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightUpperUnitriangularIdempotentIndepCharacterStatement
import Theorems.hex_89.hex_1d.Thm_GlobalTheory_BadCount_wtOf_eUk_indep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (k : Fin 2) (ψ ψ' : AddChar (ZMod (D.host.g k)) ℂ), ψ ≠ 1 → ψ' ≠ 1 → ∀ f, wtOf D k (eUk D k ψ) f = wtOf D k (eUk D k ψ') f := by
  first | exact @GlobalTheory.BadCount.wtOf_eUk_indep | exact GlobalTheory.BadCount.wtOf_eUk_indep | (intros; apply GlobalTheory.BadCount.wtOf_eUk_indep <;> assumption)
end _root_.GlobalTheory.T

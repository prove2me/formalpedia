-- Prove2me | solution 1 for GlobalTheory.T.weight_upperUnitriangularIdempotent_indep_character
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:28:04.456364+00:00
-- url     : https://prove2.me/submissions/7c24f4e2-5f16-42a5-a894-975df1297be7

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
theorem solution : ∀ (D : D7) (k : Fin 2) (ψ ψ' : AddChar (ZMod (D.host.g k)) ℂ), ψ ≠ 1 → ψ' ≠ 1 → ∀ f, wtOf D k (eUk D k ψ) f = wtOf D k (eUk D k ψ') f := by
  first | exact @GlobalTheory.BadCount.wtOf_eUk_indep | exact GlobalTheory.BadCount.wtOf_eUk_indep | (intros; apply GlobalTheory.BadCount.wtOf_eUk_indep <;> assumption)

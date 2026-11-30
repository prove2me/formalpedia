-- Prove2me | solution 1 for UpperTheory.Zero.LLC.CharacterSumPairs.sum_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:38:21.319498+00:00
-- url     : https://prove2.me/submissions/85ce8f30-258d-40bc-ab32-64a86b3877d4

import Mathlib
import Definitions.hex_db.hex_87.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SumChar
import Definitions.hex_af.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinChar
import Theorems.hex_2a.hex_19.Thm_UpperTheory_Reformulated_B_Qe46_sum_char


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ComplexConjugate
open UpperTheory UpperTheory.Zero UpperTheory.Zero.LLC UpperTheory.Zero.LLC.CharacterSumPairs
variable {G : Type} [CommGroup G] [Fintype G]
namespace UpperTheory.Zero.LLC.CharacterSumPairs
theorem _root_.solution (χ : G →* ℂˣ) (h : χ ≠ 1) : ∑ z, ((χ z : ℂˣ) : ℂ) = 0 :=
  _root_.UpperTheory.Reformulated.B.Qe46.sum_char χ h
end UpperTheory.Zero.LLC.CharacterSumPairs

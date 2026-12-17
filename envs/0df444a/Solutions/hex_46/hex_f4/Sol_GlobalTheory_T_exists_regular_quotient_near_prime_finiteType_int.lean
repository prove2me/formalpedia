-- Prove2me | solution 1 for GlobalTheory.T.exists_regular_quotient_near_prime_finiteType_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:11:02.105204+00:00
-- url     : https://prove2.me/submissions/fe086ddb-7a16-4e34-8586-f47b630a3433

import Mathlib
import Definitions.hex_7c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularQuotientNearPrimeFiniteTypeInt
import Mathlib
import Definitions.hex_25.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularQuotientNearPrimeFiniteTypeIntStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fe.hex_a5.Thm_GlobalTheory_generically_regular_quotient_of_finiteType_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B : Type) [CommRing B] [Algebra.FiniteType ℤ B] (p : Ideal B) [p.IsPrime], ∃ g, g ∉ p ∧ ∀ (q : Ideal B) [q.IsPrime], p ≤ q → g ∉ q → IsRegularLocalRing (Localization.AtPrime q ⧸ p.map (algebraMap B (Localization.AtPrime q))) := by
  first | exact @GlobalTheory.generically_regular_quotient_of_finiteType_int | exact GlobalTheory.generically_regular_quotient_of_finiteType_int | (intros; apply GlobalTheory.generically_regular_quotient_of_finiteType_int <;> assumption)
end _root_.GlobalTheory.T

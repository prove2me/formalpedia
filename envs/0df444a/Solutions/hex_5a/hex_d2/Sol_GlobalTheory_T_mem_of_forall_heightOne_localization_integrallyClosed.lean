-- Prove2me | solution 1 for GlobalTheory.T.mem_of_forall_heightOne_localization_integrallyClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T00:31:13.201432+00:00
-- url     : https://prove2.me/submissions/e5261b88-4cc6-48f6-8881-388cf6ee2cec

import Mathlib
import Definitions.hex_f9.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfForallHeightOneLocalizationIntegrallyClosed
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_6f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfForallHeightOneLocalizationIntegrallyClosedStatement
import Theorems.hex_b9.hex_a1.Thm_GlobalTheory_NormalHeightOne_mem_of_forall_height_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A K : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K] (z : K), (∀ Q : Ideal A, Q.IsPrime → Q.height = 1 → ∃ r c : A, r ∉ Q ∧ algebraMap A K r * z = algebraMap A K c) → ∃ c : A, z = algebraMap A K c := by
  first | (exact @GlobalTheory.NormalHeightOne.mem_of_forall_height_eq_one) | (exact GlobalTheory.NormalHeightOne.mem_of_forall_height_eq_one) | (intros; apply GlobalTheory.NormalHeightOne.mem_of_forall_height_eq_one <;> assumption)
end _root_.GlobalTheory.T

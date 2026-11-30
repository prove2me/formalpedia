-- Prove2me | solution 1 for GlobalTheory.T.exists_addHom_zmod_prime_pow_one_of_not_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:24:35.78459+00:00
-- url     : https://prove2.me/submissions/a66237b3-abd9-4634-b410-68a725d4bfb5

import Mathlib
import Definitions.hex_1e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAddHomZmodPrimePowOneOfNotIsUnit
import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_04.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAddHomZmodPrimePowOneOfNotIsUnitStatement
import Theorems.hex_11.hex_95.Thm_GlobalTheory_exists_addHom_zmod_pow_one_of_not_isUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] (l m : ℕ), l.Prime → ¬ IsUnit (l : R) → ∃ φ : R →+ ZMod (l ^ m), φ 1 = 1 ∧ ∀ x, φ ((l : R) ^ m * x) = 0 := by
  first | exact @GlobalTheory.exists_addHom_zmod_pow_one_of_not_isUnit | exact GlobalTheory.exists_addHom_zmod_pow_one_of_not_isUnit | (intros; apply GlobalTheory.exists_addHom_zmod_pow_one_of_not_isUnit; all_goals assumption)
end _root_.GlobalTheory.T

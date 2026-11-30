-- Prove2me | solution 1 for GlobalTheory.PDA.Model.exists_isStd_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:14:38.723612+00:00
-- url     : https://prove2.me/submissions/6cf27080-7895-46fb-b05f-8743c220fb99

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_83.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsStdOfInjective
import Theorems.hex_c3.hex_9d.Thm_GlobalTheory_PDA_Model_exists_isStd_of_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers TensorProduct
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Model
variable {B : Type} [CommRing B] {J : Ideal B}
namespace GlobalTheory.PDA.Model
theorem _root_.solution : ∃ η : DividedPowers ((stdPoly ℤ).ext ⊥), (stdPoly ℤ).IsStd (dividedPowersBot ℤ) η :=
  exists_isStd_of_injective ℚ (algebraMap ℤ ℚ).injective_int _ _
end GlobalTheory.PDA.Model

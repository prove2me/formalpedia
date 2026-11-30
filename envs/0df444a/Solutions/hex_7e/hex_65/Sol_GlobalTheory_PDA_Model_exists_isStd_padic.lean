-- Prove2me | solution 1 for GlobalTheory.PDA.Model.exists_isStd_padic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:14:39.805337+00:00
-- url     : https://prove2.me/submissions/4d9a5b63-9dd9-42d6-9769-a93d04e54dcd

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
theorem _root_.solution (p : ℕ) [Fact p.Prime] :
    ∃ η : DividedPowers ((stdPoly ℤ_[p]).ext (Ideal.span {(p : ℤ_[p])})),
      (stdPoly ℤ_[p]).IsStd (PadicInt.dividedPowers p) η :=
  exists_isStd_of_injective ℚ_[p] (IsFractionRing.injective ℤ_[p] ℚ_[p]) _ _
end GlobalTheory.PDA.Model

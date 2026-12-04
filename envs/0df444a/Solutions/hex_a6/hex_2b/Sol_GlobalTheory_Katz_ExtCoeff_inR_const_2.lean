-- Prove2me | solution 2 for GlobalTheory.Katz.ExtCoeff.inR_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:18:47.499033+00:00
-- url     : https://prove2.me/submissions/b9e863af-8b10-4cb7-a7bc-dffeaa4d08d9

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_f5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryTwoCoboundaryOne
import Definitions.hex_bf.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpPull2Cob1
import Theorems.hex_23.hex_2d.Thm_GlobalTheory_Katz_ExtCoeff_hasSubst_XR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory
open GlobalTheory.Katz
open GlobalTheory.Katz.ExtCoeff
variable {O E : Type} [CommRing O] [CommRing E] {d : ℕ}
namespace GlobalTheory.Katz.ExtCoeff
theorem _root_.solution {f : MvPowerSeries (Fin d) O} (hf : constantCoeff f = 0) :
    constantCoeff (inR f) = 0 :=
  constantCoeff_subst_eq_zero hasSubst_XR (fun _ => constantCoeff_X _) hf
end GlobalTheory.Katz.ExtCoeff

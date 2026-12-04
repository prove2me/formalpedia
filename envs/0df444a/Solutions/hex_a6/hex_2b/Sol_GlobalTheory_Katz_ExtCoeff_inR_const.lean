-- Prove2me | solution 1 for GlobalTheory.Katz.ExtCoeff.inR_const
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:46:46.040944+00:00
-- url     : https://prove2.me/submissions/941cab15-82ba-43b1-b72c-105022406258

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
theorem solution {f : MvPowerSeries (Fin d) O} (hf : constantCoeff f = 0) :
    constantCoeff (inR f) = 0 := by
  exact constantCoeff_subst_eq_zero hasSubst_XR (fun _ => constantCoeff_X _) hf

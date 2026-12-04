-- Prove2me | solution 1 for GlobalTheory.Katz.CobCob.constantCoeff_threeGroupsSecondVariables
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:00:24.488612+00:00
-- url     : https://prove2.me/submissions/812e4db8-eb6d-4574-afc4-c0dd3e8f966d

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_f5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryTwoCoboundaryOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory
open GlobalTheory.Katz
open GlobalTheory.Katz.CobCob
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type}
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type}
namespace GlobalTheory.Katz.CobCob
namespace _root_.GlobalTheory.Katz.CobCob
theorem _root_.solution (i : Fin d) :
    constantCoeff (_root_.GlobalTheory.Katz.x2 (R := R) i) = 0 := by
  unfold _root_.GlobalTheory.Katz.x2
  exact constantCoeff_X _
end _root_.GlobalTheory.Katz.CobCob
end GlobalTheory.Katz.CobCob

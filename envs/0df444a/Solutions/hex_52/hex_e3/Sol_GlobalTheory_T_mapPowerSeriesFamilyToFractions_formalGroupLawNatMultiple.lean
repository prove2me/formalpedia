-- Prove2me | solution 1 for GlobalTheory.T.mapPowerSeriesFamilyToFractions_formalGroupLawNatMultiple
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:17:53.019289+00:00
-- url     : https://prove2.me/submissions/6f687a04-4d08-497f-b528-f883487ff34f

import Mathlib
import Definitions.hex_a1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPowerSeriesFamilyToFractionsFormalGroupLawNat
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_cb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPowerSeriesFamilyToFractionsFormalGroupLawNatStatement
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_QLog_up_nmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
theorem solution : ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R), (∀ i, constantCoeff (μ i) = 0) → ∀ n : ℕ, up S (nmul μ n) = nmul (up S μ) n := by
  first | exact @GlobalTheory.QLog.up_nmul | exact GlobalTheory.QLog.up_nmul | (intros; apply GlobalTheory.QLog.up_nmul <;> assumption)

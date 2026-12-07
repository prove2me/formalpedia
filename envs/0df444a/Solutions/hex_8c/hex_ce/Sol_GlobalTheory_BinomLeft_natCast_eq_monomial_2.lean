-- Prove2me | solution 2 for GlobalTheory.BinomLeft.natCast_eq_monomial
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:53:26.667483+00:00
-- url     : https://prove2.me/submissions/36a64155-aeda-4e12-b40b-2cabe1143902

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_f1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffProdPowFirstAddSecondThreeGroups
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
open GlobalTheory GlobalTheory.BinomLeft
variable {R : Type} [CommRing R] {d : ℕ}
theorem solution {σ : Type} (n : ℕ) : ((n : ℕ) : MvPowerSeries σ R) = monomial 0 (n : R) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

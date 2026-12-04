-- Prove2me | solution 1 for GlobalTheory.QLog.Window.constantCoeff_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:32:02.702085+00:00
-- url     : https://prove2.me/submissions/76acdfec-6ee2-415a-a014-1b101f513fc8

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffFrob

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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.Window
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] {d : ℕ}
  {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B}
namespace GlobalTheory.QLog.Window
theorem _root_.solution (hμ : ∀ i, constantCoeff (μ i) = 0) (i : Fin d) :
    constantCoeff (up Q μ i) = 0 := by
  rw [up, constantCoeff_map, hμ, map_zero]
end GlobalTheory.QLog.Window

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewtonStep.mul_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:53:44.442429+00:00
-- url     : https://prove2.me/submissions/fb943909-9594-4987-b17b-5e1b0b4ae8c7

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_cf.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalInductionStatement
import Definitions.hex_53.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIdempotentComplementIffStatement
import Definitions.hex_ef.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewtonApproximationLocalToGlobal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewtonStep
variable {S : Type} [CommRing S]
namespace GlobalTheory.CompanionTheory.NewtonStep
theorem _root_.solution (d : ℕ) {e z w : S} (h : e * (z - w) = 0) :
    e * z ^ d = e * w ^ d := by
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow z w d
  linear_combination e * hc + c * h
end GlobalTheory.CompanionTheory.NewtonStep

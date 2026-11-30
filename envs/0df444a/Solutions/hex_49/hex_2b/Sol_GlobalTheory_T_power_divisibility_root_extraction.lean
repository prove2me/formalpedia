-- Prove2me | solution 1 for GlobalTheory.T.power_divisibility_root_extraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:51:16.281639+00:00
-- url     : https://prove2.me/submissions/1941c064-ec75-4b4e-a08e-21a59d365c00

import Mathlib
import Definitions.hex_c0.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowerDivisibilityRootExtraction
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_e1.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowerDivisibilityRootExtractionStatement
import Theorems.hex_56.hex_0d.Thm_GlobalTheory_CompanionTheory_ValPowDvd_dvd_of_pow_mul_dvd_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {S : Type} [CommRing S] (ϖ : S), ϖ ∈ nonZeroDivisors S → Val ϖ → ∀ (z : S) (m d : ℕ), 0 < d → ϖ ^ (m * d) ∣ z ^ d → ϖ ^ m ∣ z := by
  first | exact @GlobalTheory.CompanionTheory.ValPowDvd.dvd_of_pow_mul_dvd_pow | exact GlobalTheory.CompanionTheory.ValPowDvd.dvd_of_pow_mul_dvd_pow | (intros; apply GlobalTheory.CompanionTheory.ValPowDvd.dvd_of_pow_mul_dvd_pow <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AicLimit.mem_pow_smul_top_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:25:51.638563+00:00
-- url     : https://prove2.me/submissions/69f966d9-6914-4563-a5d9-6a81169c8b7a

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_b6.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsolutelyIntegrallyClosedOfNewton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AicLimit
namespace GlobalTheory.CompanionTheory.AicLimit
theorem _root_.solution {S : Type} [CommRing S] (t y : S) (n : ℕ) :
    y ∈ ((Ideal.span {t}) ^ n • ⊤ : Submodule S S) ↔ t ^ n ∣ y := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
end GlobalTheory.CompanionTheory.AicLimit

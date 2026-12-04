-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerAcr.nil_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:51:18.146187+00:00
-- url     : https://prove2.me/submissions/477b89c3-629f-4b08-aa26-142e10b8f484

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_b5.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingUniversalPropertyStatement
import Definitions.hex_a8.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleLiftingOfNilIdeal
import Definitions.hex_46.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExtensionLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerAcr
namespace GlobalTheory.CompanionTheory.TowerAcr
theorem _root_.solution {E : Type} [CommRing E] {l n : ℕ} (hln : (l : E) ^ n = 0) (J : Ideal E)
    (hJ : ∀ u ∈ J, u ^ l ∈ Ideal.span {(l : E)}) : ∀ u ∈ J, IsNilpotent u := by
  intro u hu
  have hu' := hJ u hu
  rw [Ideal.mem_span_singleton] at hu'
  obtain ⟨c, hc⟩ := hu'
  exact ⟨l * n, by rw [pow_mul, hc, mul_pow, hln, zero_mul]⟩
end GlobalTheory.CompanionTheory.TowerAcr

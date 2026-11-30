-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Flat.continuous_torusPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:18:59.033841+00:00
-- url     : https://prove2.me/submissions/34c77399-7175-4e21-90e8-fec4d3a881d2

import Mathlib
import Definitions.hex_28.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PoissonIntegralPuncturedDisc
import Definitions.hex_97.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralAngMeas
import Definitions.hex_2f.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PolydiscPoissonReproducesHarmonic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar.PB.Flat
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Flat
namespace GlobalTheory.CompanionTheory.Ar.PB.Flat
theorem _root_.solution {n : ℕ} (ρ : ℝ) : Continuous (torusPt (n := n) ρ) :=
  continuous_pi fun i => (continuous_circleMap 0 ρ).comp (continuous_apply i)
end GlobalTheory.CompanionTheory.Ar.PB.Flat

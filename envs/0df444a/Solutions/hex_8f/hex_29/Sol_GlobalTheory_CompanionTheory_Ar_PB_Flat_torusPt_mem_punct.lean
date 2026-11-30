-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Flat.torusPt_mem_punct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:21:00.021711+00:00
-- url     : https://prove2.me/submissions/e009d91e-e958-43e0-9367-37cfb5a9296c

import Mathlib
import Definitions.hex_28.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PoissonIntegralPuncturedDisc
import Definitions.hex_97.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralAngMeas
import Definitions.hex_2f.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PolydiscPoissonReproducesHarmonic
import Theorems.hex_93.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_PB_Flat_circleMap_mem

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
theorem _root_.solution {n : ℕ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (θ : Fin n → ℝ) :
    torusPt ρ θ ∈ punct R := fun i => circleMap_mem hρ hρR (θ i)
end GlobalTheory.CompanionTheory.Ar.PB.Flat

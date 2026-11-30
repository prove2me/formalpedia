-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Flat.Smooth.ae_mem_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:19:17.018526+00:00
-- url     : https://prove2.me/submissions/2775adda-aa3a-4da6-9bed-6c435381c738

import Mathlib
import Definitions.hex_97.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralAngMeas
import Definitions.hex_94.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PolydiscPoissonSmooth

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Flat GlobalTheory.CompanionTheory.Ar.PB.Flat.Smooth
namespace GlobalTheory.CompanionTheory.Ar.PB.Flat.Smooth
theorem _root_.solution (n : ℕ) :
    ∀ᵐ θ ∂(Measure.pi fun _ : Fin n => angMeas), ∀ i, θ i ∈ Set.Ioc 0 (2 * Real.pi) := by
  have h1 : ∀ᵐ t ∂angMeas, t ∈ Set.Ioc 0 (2 * Real.pi) :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem measurableSet_Ioc)
  rw [ae_all_iff]
  intro i
  exact Measure.tendsto_eval_ae_ae.eventually h1
end GlobalTheory.CompanionTheory.Ar.PB.Flat.Smooth

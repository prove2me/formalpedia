-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Flat.integral_angMeas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:19:06.346027+00:00
-- url     : https://prove2.me/submissions/aba4ab94-eaaf-48ff-bfef-0b344d97b5d4

import Mathlib
import Definitions.hex_97.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralAngMeas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Flat
open MeasureTheory Real
namespace GlobalTheory.CompanionTheory.Ar.PB.Flat
theorem _root_.solution (F : ℂ → ℝ) (ρ : ℝ) :
    ∫ t, F (circleMap 0 ρ t) ∂angMeas = Real.circleAverage F 0 ρ := by
  have h : (0 : ℝ) < 2 * π := by positivity
  rw [angMeas, integral_smul_measure, Real.circleAverage_def,
    intervalIntegral.integral_of_le h.le, ENNReal.toReal_ofReal (by positivity)]
end GlobalTheory.CompanionTheory.Ar.PB.Flat

-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Giv.UClose.green_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:43:00.428518+00:00
-- url     : https://prove2.me/submissions/19e7697e-f284-4218-bd38-e0cd0d331f3a

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_0f.hex_38.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeakConvergenceOffZeroSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.UClose
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
theorem solution {N : X → ℝ} (hN : Continuous N) (ε : ℝ) :
    Measurable fun y => Real.log (1 + ε / N y ^ 2) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const

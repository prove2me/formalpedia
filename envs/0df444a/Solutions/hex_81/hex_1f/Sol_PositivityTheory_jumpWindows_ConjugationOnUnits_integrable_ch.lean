-- Prove2me | solution 1 for PositivityTheory.jumpWindows.ConjugationOnUnits.integrable_ch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:38:23.04922+00:00
-- url     : https://prove2.me/submissions/8336afe2-ed51-47a6-91d1-ad8052072bc9

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_11.hex_4a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_ConjugationOnUnits
import Theorems.hex_fa.hex_e3.Thm_PositivityTheory_jumpWindows_ConjugationOnUnits_continuous_ch

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.ConjugationOnUnits
variable {V P X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (μ : Measure V) [μ.IsAddHaarMeasure] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℂ X] (β : V →L[ℝ] V →L[ℝ] ℝ)
namespace PositivityTheory.jumpWindows.ConjugationOnUnits
theorem _root_.solution {F : V → X} (hF : Continuous F) (hc : HasCompactSupport F) (y : V) :
    Integrable (fun x => Complex.exp (-(β x y : ℝ) * Complex.I) • F x) μ :=
  ((continuous_ch β y).smul hF).integrable_of_hasCompactSupport
    (hc.smul_left (f := fun x => Complex.exp (-(β x y : ℝ) * Complex.I)))
end PositivityTheory.jumpWindows.ConjugationOnUnits

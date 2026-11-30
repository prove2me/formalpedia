-- Prove2me | solution 1 for GlobalTheory.T.measurable_abs_log_norm_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:44:04.574959+00:00
-- url     : https://prove2.me/submissions/d54d1804-fb1a-47f7-b984-5365617b446f

import Mathlib
import Definitions.hex_01.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableAbsLogNormSection
import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_0f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableAbsLogNormSectionStatement
import Theorems.hex_eb.hex_7d.Thm_GlobalTheory_AbsLogNormMeas_measurable_absLogNorm_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas d X) (L : LocPot X) (s : X → X → ℂ),
    IsPotential A L → IsSection A L s → ∀ (Y : Type) [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (μ : Y → X), Continuous μ → Measurable fun y => absLogNorm L s (μ y) := by
  first | exact @GlobalTheory.AbsLogNormMeas.measurable_absLogNorm_comp | exact GlobalTheory.AbsLogNormMeas.measurable_absLogNorm_comp | (intros; apply GlobalTheory.AbsLogNormMeas.measurable_absLogNorm_comp <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.T.lineLatticeClassMean_covolume_function
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:57:19.172751+00:00
-- url     : https://prove2.me/submissions/c151d3b4-150f-407d-a9dc-846de7639dab

import Mathlib
import Definitions.hex_ec.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanCovolumeFunction
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_46.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanCovolumeFunctionStatement
import Theorems.hex_dc.hex_0b.Thm_GlobalTheory_FlagBase_MeanCov_latMean_covAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E], IsTotallyComplex E → ∀ j : ℕ, 1 ≤ j → ∀ w : ℝ → ENNReal, Measurable w → latMean E j (fun L => w (covAt E j L)) = glVol E j * ∫⁻ t in Set.Ioi (0 : ℝ), w t / ENNReal.ofReal t := by
  first | exact @GlobalTheory.FlagBase.MeanCov.latMean_covAt | exact GlobalTheory.FlagBase.MeanCov.latMean_covAt | (intros; apply GlobalTheory.FlagBase.MeanCov.latMean_covAt <;> assumption)
end _root_.GlobalTheory.T

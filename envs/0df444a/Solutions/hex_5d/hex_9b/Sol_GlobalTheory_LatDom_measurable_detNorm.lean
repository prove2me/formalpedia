-- Prove2me | solution 1 for GlobalTheory.LatDom.measurable_detNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:11:08.228886+00:00
-- url     : https://prove2.me/submissions/871c5bd0-31de-4a75-aba8-5aab07f6a321

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_LatDom_continuous_detNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.LatDom
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.LatDom
theorem _root_.solution : Measurable (detNorm E j) := continuous_detNorm.measurable
end GlobalTheory.LatDom

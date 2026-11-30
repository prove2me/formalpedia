-- Prove2me | solution 1 for GroundTheory.Global.integrable_mul_adelicChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:07.948458+00:00
-- url     : https://prove2.me/submissions/5900c8ba-9254-4ee9-bda9-6faabd6a492e

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Theorems.hex_32.hex_58.Thm_GroundTheory_Global_continuous_adelicChar_mul_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure Filter
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution {F : 𝔸[K] → ℂ} (hF : Integrable F (adeleMeasure K))
    (y : 𝔸[K]) :
    Integrable (fun x ↦ F x * (adelicChar K (x * y) : ℂ)) (adeleMeasure K) :=
  hF.mono (hF.1.mul (continuous_adelicChar_mul_const y).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by rw [norm_mul, Circle.norm_coe, mul_one])
end GroundTheory.Global

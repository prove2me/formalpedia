-- Prove2me | solution 1 for GroundTheory.Global.integrable_schwartz_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:43:34.467322+00:00
-- url     : https://prove2.me/submissions/0700722a-40ce-4b6a-8e9f-942be5a4f65f

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Theorems.hex_e8.hex_6f.Thm_GroundTheory_Global_measurePreserving_measurableEquivMixedSpace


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
theorem _root_.solution (φ : 𝓢(mixedSpace K, ℂ)) :
    Integrable (fun z ↦ φ (homeomorphMixedSpace K z)) (infiniteAdeleMeasure K) :=
  ((measurePreserving_measurableEquivMixedSpace K).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).mpr (φ.integrable (μ := selfDualMeasure K))
end GroundTheory.Global

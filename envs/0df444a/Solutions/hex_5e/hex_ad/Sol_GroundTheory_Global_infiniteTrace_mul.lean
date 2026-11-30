-- Prove2me | solution 1 for GroundTheory.Global.infiniteTrace_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:43:21.983237+00:00
-- url     : https://prove2.me/submissions/1d694040-8a9a-40ca-b55c-480483dee3a9

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Theorems.hex_3b.hex_58.Thm_GroundTheory_Global_homeomorphMixedSpace_mul
import Theorems.hex_6a.hex_1c.Thm_GroundTheory_Global_mixedTraceForm_apply
import Theorems.hex_03.hex_db.Thm_GroundTheory_Global_mixedTrace_homeomorphMixedSpace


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
theorem _root_.solution (x y : InfiniteAdeleRing K) :
    infiniteTrace K (x * y) =
      mixedTraceForm K (homeomorphMixedSpace K x) (homeomorphMixedSpace K y) := by
  rw [← mixedTrace_homeomorphMixedSpace, homeomorphMixedSpace_mul, mixedTraceForm_apply]
end GroundTheory.Global

-- Prove2me | solution 1 for GroundTheory.Global.measurableSet_fundamentalSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T01:28:02.743724+00:00
-- url     : https://prove2.me/submissions/e499a377-c1ad-4869-a3e8-7896ead63b9f

import Mathlib
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_ea.hex_74.Def_GroundTheory_GlobalFields_TateThesis_TraceFourier
import Definitions.hex_f2.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasurable
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Theorems.hex_98.hex_b7.Thm_GroundTheory_Global_isOpen_integralFiniteAdeles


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
open NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise Classical
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution : MeasurableSet (fundamentalSet K) :=
  ((homeomorphMixedSpace K).measurable (ZSpan.fundamentalDomain_measurableSet _)).prod
    isOpen_integralFiniteAdeles.measurableSet
end GroundTheory.Global

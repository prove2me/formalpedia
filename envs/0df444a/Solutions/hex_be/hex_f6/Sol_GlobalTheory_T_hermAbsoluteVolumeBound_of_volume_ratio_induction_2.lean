-- Prove2me | solution 2 for GlobalTheory.T.hermAbsoluteVolumeBound_of_volume_ratio_induction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:10:39.318004+00:00
-- url     : https://prove2.me/submissions/b7936af1-e717-4dbc-ab72-bfc651177902

import Mathlib
import Definitions.hex_07.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermAbsoluteVolumeBoundOfVolumeRatioInduction
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_2f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermAbsoluteVolumeBoundOfVolumeRatioInductionStatement
import Theorems.hex_bb.hex_d6.Thm_GlobalTheory_FlagMeas_AbsVol_absoluteVolume_of_volumeStep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : VolumeStep → AbsoluteVolume := by
  first | exact @GlobalTheory.FlagMeas.AbsVol.absoluteVolume_of_volumeStep | exact GlobalTheory.FlagMeas.AbsVol.absoluteVolume_of_volumeStep | (intros; apply GlobalTheory.FlagMeas.AbsVol.absoluteVolume_of_volumeStep <;> assumption)
end _root_.GlobalTheory.T

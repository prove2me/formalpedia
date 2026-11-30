-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_LogNormHolo_full_6c7970ef4215
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:35:19.729214+00:00
-- url     : https://prove2.me/submissions/4b791e52-f176-44af-913f-295c360f2cca

import Mathlib
import Definitions.hex_10.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StRegSectionParts
import Definitions.hex_11.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLogNormHolo
import Theorems.hex_1f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousOn_of_holoOn_63b739bfa1e3
import Theorems.hex_a9.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_logNormHolo_of_continuousOn_22c48ed5e62b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm.M (FinHolAtlas)
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace LogNormHolo
theorem _root_.solution : LogNormHolo.Statement := by
  intro X _ D A W g hW hg hne y hy
  exact logNormHolo_of_continuousOn A hW hg (continuousOn_of_holoOn A hg) hne hy
end LogNormHolo
end GroundTheory.Heights₂.Heights.AnalyticLimit

-- Prove2me | solution 1 for GlobalTheory.T.volume_signature_indep_and_classNumberItems
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:05:31.329313+00:00
-- url     : https://prove2.me/submissions/9dacf51b-569c-479c-b622-35ff6478ca35

import Mathlib
import Definitions.hex_1c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolumeSignatureIndepAndClassNumberItems
import Definitions.hex_03.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PNamed
import Definitions.hex_df.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VolumeSignatureIndepAndClassNumberItemsStatement
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_9b.hex_b0.Thm_GlobalTheory_Glob_volSigIndep_and_classItemsAt_of_massRatioUnderVolume


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : (∀ D : D7, Formalism.MainNotions.RT.MassRatioUnderVolume D) → ∀ D : D7, VolSigIndep D ∧ ClassItemsAt D (D.sp.Y 0).rank := by
  first | exact @GlobalTheory.Glob.volSigIndep_and_classItemsAt_of_massRatioUnderVolume | exact GlobalTheory.Glob.volSigIndep_and_classItemsAt_of_massRatioUnderVolume | (intros; apply GlobalTheory.Glob.volSigIndep_and_classItemsAt_of_massRatioUnderVolume <;> assumption)
end _root_.GlobalTheory.T

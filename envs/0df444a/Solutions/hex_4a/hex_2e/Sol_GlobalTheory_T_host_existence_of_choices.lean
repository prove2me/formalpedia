-- Prove2me | solution 1 for GlobalTheory.T.host_existence_of_choices
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:53:26.191486+00:00
-- url     : https://prove2.me/submissions/19bb2d83-d09e-4be2-a8c4-01c8b52a68d9

import Mathlib
import Definitions.hex_3d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HostExistenceOfChoices
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_3f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HostExistenceOfChoicesStatement
import Theorems.hex_a7.hex_be.Thm_GlobalTheory_EX_HostExist_hostEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
set_option maxHeartbeats 1000000
theorem solution : QDChoice → ThinChoice → NormPrimes → SmallPrimeOne → TopsChoice → HostEx := by
  first | exact @GlobalTheory.EX.HostExist.hostEx | exact GlobalTheory.EX.HostExist.hostEx | (intros; apply GlobalTheory.EX.HostExist.hostEx <;> assumption)

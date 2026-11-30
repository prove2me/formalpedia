-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.DepthCond.level_condition_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:28:08.730974+00:00
-- url     : https://prove2.me/submissions/d659894f-38d9-4bd1-854a-4fc5b69c4034

import Mathlib
import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_f1.hex_70.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCondPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond
open Formalism.L2.DIV Formalism.BasicNotions
namespace Formalism.L2.Indef.Tree.DepthCond
theorem _root_.solution : LevelCore := by
  intro e T ν s n X he hT hTν hs hX
  have he' : 1 / e ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) he
  have hexp : T * (ν + 1) = T * ν + T := by ring
  linarith
end Formalism.L2.Indef.Tree.DepthCond

-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.CharacteristicFromRanks.vR_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:37:10.649696+00:00
-- url     : https://prove2.me/submissions/ef58754f-07a3-4eab-9948-da33548c7e99

import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_CharacterGerms_Interface
import Definitions.hex_96.hex_2d.Def_Formalism_LocalToGlobal_CharacterGerms_ExistsStrictMonoMinor
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_CharacterGerms_CharacteristicFromRanks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.CharacteristicFromRanks
variable {C : Type} [Field C]
theorem solution (V : VF C) (x : intR V) : vR V x = V.v (x : C) := by 
  rfl

-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.ne_zero_of_v
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:09:08.060588+00:00
-- url     : https://prove2.me/submissions/403ee1ad-659f-4bb5-b765-98469f48f3c8

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr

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
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.IndAr
theorem _root_.solution {x : C} (hx : V.v x = 0) : x ≠ 0 := by
  intro h
  rw [h, AddValuation.map_zero] at hx
  exact WithTop.top_ne_zero hx
end Formalism.L2.FormalSeriesBounds.IndAr

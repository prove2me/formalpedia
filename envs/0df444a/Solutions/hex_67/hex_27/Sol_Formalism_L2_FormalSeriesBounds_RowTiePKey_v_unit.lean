-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePKey.v_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:40:31.25751+00:00
-- url     : https://prove2.me/submissions/6bef143d-28b6-4a62-98a8-b1050aee49ca

import Definitions.hex_aa.hex_98.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDef
import Definitions.hex_ef.hex_d9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyDelta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePKey
open RowTiePE0
variable {C : Type} [Field C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.RowTiePKey
theorem _root_.solution {x : C} (hx : V.MM (x - 1)) : V.v x = 0 := by
  unfold VF.MM at hx
  have h1 : V.v (1 : C) = 0 := AddValuation.map_one _
  have e : x = (x - 1) + 1 := by ring
  rw [e, AddValuation.map_add_of_distinct_val _ (by rw [h1]; exact ne_of_gt hx), h1]
  exact min_eq_right hx.le
end Formalism.L2.FormalSeriesBounds.RowTiePKey

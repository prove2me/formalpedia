-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.valuation_nonneg_of_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:09:12.752467+00:00
-- url     : https://prove2.me/submissions/9e97e700-d7a8-45a8-8d58-5abea6a26e44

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
theorem _root_.solution {x : C} (hx : V.v x = 0) : V.Ge 0 x := by
  unfold VF.Ge
  rw [hx]
  simp
end Formalism.L2.FormalSeriesBounds.IndAr

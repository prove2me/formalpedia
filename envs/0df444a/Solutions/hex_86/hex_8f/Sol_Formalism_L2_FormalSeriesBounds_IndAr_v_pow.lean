-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.v_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:42:23.656145+00:00
-- url     : https://prove2.me/submissions/d749fd4a-a5a5-4abd-bbfc-c8a9529bdc63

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
theorem _root_.solution {x : C} (hx : V.v x = 0) (n : ℕ) : V.v (x ^ n) = 0 := by
  rw [AddValuation.map_pow, hx, smul_zero]
end Formalism.L2.FormalSeriesBounds.IndAr

-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.mm_mul_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:42:12.451568+00:00
-- url     : https://prove2.me/submissions/5be83c1a-10ae-409e-a666-9ed31fa28d9b

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Theorems.hex_cc.hex_83.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_symm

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
theorem _root_.solution {a b : C} (ha : V.MM a) (hb : V.Ge 0 b) : V.MM (a * b) := by
  unfold VF.MM at *
  unfold VF.Ge at hb
  rw [AddValuation.map_mul]
  have hb' : (0 : WithTop ℝ) ≤ V.v b := by simpa using hb
  calc (0 : WithTop ℝ) < V.v a := ha
    _ = V.v a + 0 := (add_zero _).symm
    _ ≤ V.v a + V.v b := add_le_add le_rfl hb'
end Formalism.L2.FormalSeriesBounds.IndAr

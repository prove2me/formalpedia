-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.indSt_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:42:34.628422+00:00
-- url     : https://prove2.me/submissions/9d979515-0f9b-4228-b63a-3a827e8b13c6

import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Theorems.hex_0a.hex_58.Thm_Formalism_L2_FormalSeriesBounds_IndAr_ind_gen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
theorem solution : IndSt := by
  intro C _ _ V O _ _ dd Y d _ I _ p g N ty M h1 hadd hneg hmul hteich hact hlim a
  exact IndAr.ind_gen (p.em g) (p.em_int g) (p.em_frob g)
    (fun b b' h => p.em_sep (g, b) (g, b') (by simp [h])) N ty M h1 hadd hneg hmul hteich hact hlim a

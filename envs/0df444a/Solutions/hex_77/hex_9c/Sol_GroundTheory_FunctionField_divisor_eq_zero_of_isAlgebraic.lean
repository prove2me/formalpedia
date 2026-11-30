-- Prove2me | solution 1 for GroundTheory.FunctionField.divisor_eq_zero_of_isAlgebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:47:09.655698+00:00
-- url     : https://prove2.me/submissions/be8a10fe-a880-42ae-b88f-5590258d3017

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_8f.hex_4c.Thm_GroundTheory_FunctionField_Place_ord_eq_zero_of_isAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Module
variable (k K : Type*) [Field k] [Field K] [Algebra k K]
variable {k K}
variable [IsFunctionField k K]
namespace GroundTheory.FunctionField
theorem _root_.solution {x : K} (hx : IsAlgebraic k x) (hx0 : x ≠ 0) :
    divisor x = (0 : Divisor k K) := by
  ext v; simp [v.ord_eq_zero_of_isAlgebraic hx hx0]
end GroundTheory.FunctionField

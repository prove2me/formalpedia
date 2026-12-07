-- Prove2me | solution 2 for GroundTheory.FunctionField.divisorHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:56:53.009674+00:00
-- url     : https://prove2.me/submissions/edaab76f-e455-4805-825a-3de67564f8d2

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Module
variable (k K : Type*) [Field k] [Field K] [Algebra k K]
variable {k K}
variable [IsFunctionField k K]
theorem solution (x : Kˣ) : divisorHom (Additive.ofMul x) = (divisor (x : K) : Divisor k K) := by 
  rfl

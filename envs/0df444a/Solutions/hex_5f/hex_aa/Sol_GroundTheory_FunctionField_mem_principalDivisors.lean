-- Prove2me | solution 1 for GroundTheory.FunctionField.mem_principalDivisors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:12:19.000125+00:00
-- url     : https://prove2.me/submissions/352a69dd-a7c9-4928-80c1-bed68ba044b8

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
namespace GroundTheory.FunctionField
theorem _root_.solution {D : Divisor k K} :
    D ∈ principalDivisors k K ↔ ∃ x : K, x ≠ 0 ∧ divisor x = D := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (Additive.toMul x).ne_zero, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Additive.ofMul (Units.mk0 x hx), rfl⟩
end GroundTheory.FunctionField

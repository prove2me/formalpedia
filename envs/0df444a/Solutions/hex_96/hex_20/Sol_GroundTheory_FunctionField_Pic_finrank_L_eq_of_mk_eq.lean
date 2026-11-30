-- Prove2me | solution 1 for GroundTheory.FunctionField.Pic.finrank_L_eq_of_mk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:36:07.897212+00:00
-- url     : https://prove2.me/submissions/e966c0c3-3e07-43f3-a6eb-58621984c414

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Theorems.hex_c3.hex_ea.Thm_GroundTheory_FunctionField_Divisor_finrank_L_add_divisor
import Theorems.hex_5f.hex_aa.Thm_GroundTheory_FunctionField_mem_principalDivisors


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
open Module Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable [IsFunctionField k K]
open GroundTheory.FunctionField.Pic
namespace GroundTheory.FunctionField.Pic
theorem _root_.solution {D E : Divisor k K}
    (h : (QuotientAddGroup.mk D : Pic k K) = QuotientAddGroup.mk E) :
    finrank k (Divisor.L E) = finrank k (Divisor.L D) := by
  rw [QuotientAddGroup.eq] at h
  obtain ⟨x, hx, hxD⟩ := mem_principalDivisors.1 h
  have hE : E = D + divisor x := by rw [hxD]; abel
  rw [hE, Divisor.finrank_L_add_divisor D hx]
end GroundTheory.FunctionField.Pic

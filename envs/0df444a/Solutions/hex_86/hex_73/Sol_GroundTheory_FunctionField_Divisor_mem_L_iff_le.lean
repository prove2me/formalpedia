-- Prove2me | solution 1 for GroundTheory.FunctionField.Divisor.mem_L_iff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:01:09.347804+00:00
-- url     : https://prove2.me/submissions/1f1dbfcd-4fdb-4a08-8793-4986e43c5534

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Theorems.hex_ac.hex_1e.Thm_GroundTheory_FunctionField_Divisor_mem_L
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_ad.hex_39.Thm_GroundTheory_FunctionField_Place_valuation_le_exp_iff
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
open GroundTheory.FunctionField.Divisor
namespace GroundTheory.FunctionField.Divisor
theorem _root_.solution {D : Divisor k K} {z : K} (hz : z ≠ 0) :
    z ∈ L D ↔ 0 ≤ divisor z + D := by
  rw [mem_L, Finsupp.le_def]
  refine forall_congr' fun v => ?_
  rw [v.valuation_le_exp_iff hz]
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, divisor_apply]
  omega
end GroundTheory.FunctionField.Divisor

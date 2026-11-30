-- Prove2me | solution 1 for GroundTheory.FunctionField.Divisor.finrank_L_le_deg_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:22:22.416059+00:00
-- url     : https://prove2.me/submissions/661ad021-6233-4cf1-9a6e-c90823544622

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Theorems.hex_77.hex_8d.Thm_GroundTheory_FunctionField_Divisor_finrank_L_le_of_le
import Theorems.hex_49.hex_5f.Thm_GroundTheory_FunctionField_Divisor_finrank_L_zero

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
open GroundTheory.FunctionField.Divisor
namespace GroundTheory.FunctionField.Divisor
theorem _root_.solution {D : Divisor k K} (hD : 0 ≤ D) :
    (finrank k (L D) : ℤ) ≤ deg D + finrank k (algebraicClosure k K) := by
  have := finrank_L_le_of_le hD
  rw [finrank_L_zero, map_zero] at this
  omega
end GroundTheory.FunctionField.Divisor

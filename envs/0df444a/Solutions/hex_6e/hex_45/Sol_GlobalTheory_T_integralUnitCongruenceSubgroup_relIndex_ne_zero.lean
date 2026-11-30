-- Prove2me | solution 1 for GlobalTheory.T.integralUnitCongruenceSubgroup_relIndex_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:11:29.470881+00:00
-- url     : https://prove2.me/submissions/98d217b0-b91a-4d2f-8d99-f76da2bf7a84

import Mathlib
import Definitions.hex_c3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitCongruenceSubgroupRelIndexNeZero
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
import Definitions.hex_a3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitCongruenceSubgroupRelIndexNeZeroStatement
import Theorems.hex_d7.hex_38.Thm_GlobalTheory_CMVal_LatEnt_relIndex_congr_radN_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (N : ℕ), 0 < N → (congr (radN E N)).relIndex (congr (fun _ => 1)) ≠ 0 := by
  first | exact @GlobalTheory.CMVal.LatEnt.relIndex_congr_radN_ne_zero | exact GlobalTheory.CMVal.LatEnt.relIndex_congr_radN_ne_zero | (intros; apply GlobalTheory.CMVal.LatEnt.relIndex_congr_radN_ne_zero <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.coeff_eq_of_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:45:11.028627+00:00
-- url     : https://prove2.me/submissions/7558a70a-3419-4512-8b57-b39319b0a7e7

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable (p : ℕ) [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
variable [CharP L p] [PerfectRing L p]
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution {a b : WittVector p L} {m : ℕ}
    (h : a - b ∈ span {(p : WittVector p L) ^ m}) {i : ℕ} (hi : i < m) : a.coeff i = b.coeff i :=
  le_coeff_eq_iff_le_sub_coeff_eq_zero.2 ((mem_span_p_pow_iff_le_coeff_eq_zero _ _).1 h) i hi
end GroundTheory.PAdicHodge.ExtRobba

-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.coeffB_invSelf_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:45:23.500541+00:00
-- url     : https://prove2.me/submissions/52c6615b-cfb9-4e1e-94d8-11c37e9fa9c9

import Mathlib
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
import Theorems.hex_d3.hex_f8.Thm_GroundTheory_PAdicHodge_TeichLift_invSelf_pow_mul_pow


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
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (c : ℕ) :
    T.coeffB (IsLocalization.Away.invSelf T.π ^ c) = fun k => T.zcoeff 1 (k + c) := by
  refine T.coeffB_eq ?_
  rw [T.invSelf_pow_mul_pow, map_one]
end GroundTheory.PAdicHodge.TeichLift

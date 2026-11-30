-- Prove2me | solution 1 for GroundTheory.PAdicHodge.DMTeich.IsInt.of_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:24:03.191821+00:00
-- url     : https://prove2.me/submissions/458ab49d-4d5a-4db5-9432-a3dbdff63690

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Theorems.hex_82.hex_c4.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_pow_mul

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
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
variable {U}
namespace GroundTheory.PAdicHodge.DMTeich
namespace IsInt
theorem _root_.solution {n t : ℤ} {a : T.B} (ha : IsInt U n (U.ϖ ^ t * a)) :
    IsInt U (n - t) a := by
  have := ha.pow_mul (-t)
  rwa [← mul_assoc, ← zpow_add₀ U.ϖ_ne_zero, neg_add_cancel, zpow_zero, one_mul,
    neg_add_eq_sub] at this
end IsInt
end GroundTheory.PAdicHodge.DMTeich

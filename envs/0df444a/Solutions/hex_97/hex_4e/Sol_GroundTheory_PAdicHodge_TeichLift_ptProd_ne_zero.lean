-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.ptProd_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:43:22.422622+00:00
-- url     : https://prove2.me/submissions/f336fd97-3f23-4642-b2bb-95badc94078a

import Mathlib
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Theorems.hex_a3.hex_06.Thm_GroundTheory_PAdicHodge_TeichLift_ptProd_cons
import Theorems.hex_16.hex_55.Thm_GroundTheory_PAdicHodge_TeichLift_ptExt_ne_zero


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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (l : List T.Pt) : T.ptProd ρ0 l ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero
  | cons P l ih => rw [ptProd_cons]; exact mul_ne_zero (T.ptExt_ne_zero P.2) ih
end GroundTheory.PAdicHodge.TeichLift

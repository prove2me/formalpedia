-- Prove2me | solution 1 for GroundTheory.PAdicHodge.DMTeich.eq_zero_of_forall_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:38:11.443521+00:00
-- url     : https://prove2.me/submissions/49271847-d010-4043-bc1c-d70ab7dc2b0f

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Theorems.hex_03.hex_59.Thm_GroundTheory_PAdicHodge_DMTeich_sMod_iff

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
namespace GroundTheory.PAdicHodge.DMTeich
theorem _root_.solution (x : Γ) (h : ∀ n, x ∈ Ideal.span {U.ϖ0 ^ n}) : x = 0 := by
  have := T.isAdicComplete
  exact IsHausdorff.haus' (I := Ideal.span {T.π}) x (fun n => by
    rw [sMod_iff U, sub_zero]
    exact h n)
end GroundTheory.PAdicHodge.DMTeich

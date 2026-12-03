-- Prove2me | solution 2 for GroundTheory.PAdicHodge.DMTeich.ord_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:02:49.794559+00:00
-- url     : https://prove2.me/submissions/2969a21c-1d70-4b78-a7e7-a831184e4105

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Theorems.hex_50.hex_4b.Thm_GroundTheory_PAdicHodge_DMTeich_ord_spec
import Theorems.hex_bd.hex_00.Thm_GroundTheory_PAdicHodge_DMTeich_ord_eq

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
theorem _root_.solution {a : T.B} (ha : a ≠ 0) (t : ℤ) :
    ord U (U.ϖ ^ t * a) = t + ord U a := by
  obtain ⟨u, hu⟩ := ord_spec (U := U) ha
  refine ord_eq (u := u) ?_
  conv_lhs => rw [hu]
  rw [zpow_add₀ U.ϖ_ne_zero]
  ring
end GroundTheory.PAdicHodge.DMTeich

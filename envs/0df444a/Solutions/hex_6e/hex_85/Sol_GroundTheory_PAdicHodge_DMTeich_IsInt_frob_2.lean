-- Prove2me | solution 2 for GroundTheory.PAdicHodge.DMTeich.IsInt.frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T13:48:58.78468+00:00
-- url     : https://prove2.me/submissions/d492f259-1e4c-497c-9867-eb09180f33ce

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Theorems.hex_24.hex_e1.Thm_P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif_frob___633d2ba0b5db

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
theorem _root_.solution {n : ℤ} {a : T.B} (ha : IsInt U n a) : IsInt U n (F.toB a) := by
  obtain ⟨x, rfl⟩ := ha
  exact ⟨F.φ x, by rw [map_mul, map_zpow₀, U.frob_ϖ, TeichFrob.toB_algebraMap]⟩
end IsInt
end GroundTheory.PAdicHodge.DMTeich

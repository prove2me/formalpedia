-- Prove2me | solution 1 for GroundTheory.PAdicHodge.DMTeich.res_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:00.969832+00:00
-- url     : https://prove2.me/submissions/075caf5a-ca37-40e0-917c-1de997772ccf

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Theorems.hex_c5.hex_67.Thm_GroundTheory_PAdicHodge_DMTeich_res_algebraMap
import Theorems.hex_3f.hex_99.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_exists_eq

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
theorem _root_.solution {a : T.B} (ha : IsInt U 0 a) : res U (F.toB a) = res U a ^ p ^ F.a := by
  obtain ⟨x, rfl⟩ := ha.exists_eq
  rw [TeichFrob.toB_algebraMap, res_algebraMap, res_algebraMap, F.red_φ]
end GroundTheory.PAdicHodge.DMTeich

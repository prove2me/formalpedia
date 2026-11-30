-- Prove2me | solution 1 for GroundTheory.PAdicHodge.DMTeich.IsInt.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:24:03.980078+00:00
-- url     : https://prove2.me/submissions/59e463ea-1813-4d3c-a2f2-730446ec8e59

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Theorems.hex_fe.hex_6c.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_add
import Theorems.hex_20.hex_95.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_neg
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add
import Theorems.hex_25.hex_9d.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_neg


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
theorem _root_.solution {n : ℤ} {a b : T.B} (ha : IsInt U n a) (hb : IsInt U n b) :
    IsInt U n (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg
end IsInt
end GroundTheory.PAdicHodge.DMTeich

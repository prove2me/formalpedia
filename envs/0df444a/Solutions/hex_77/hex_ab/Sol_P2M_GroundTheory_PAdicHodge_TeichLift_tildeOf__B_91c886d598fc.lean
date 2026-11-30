-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_tildeOf__B_91c886d598fc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:00:44.999621+00:00
-- url     : https://prove2.me/submissions/6f8cbe77-6ebf-47f7-89ce-db707bc21844

import Mathlib
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
import Definitions.hex_ab.hex_d3.Def_GroundTheory_PAdicHodge_ExtRobbaFixedSum
import Definitions.hex_97.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaFixedBridge
import Theorems.hex_d3.hex_03.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ofRad__Ext_fbe22717fa4b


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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution : T.tildeOf T.πB convAll_πB = T.πTilde := by
  rw [tildeOf, ← T.ofRad_πExt fixRad]
  rfl
end GroundTheory.PAdicHodge.TeichLift

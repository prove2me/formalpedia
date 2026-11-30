-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.tildeOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:43:52.632396+00:00
-- url     : https://prove2.me/submissions/6fe1635f-5ffb-4132-b2cf-3e1eea31d6eb

import Mathlib
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
import Definitions.hex_ab.hex_d3.Def_GroundTheory_PAdicHodge_ExtRobbaFixedSum
import Definitions.hex_97.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaFixedBridge
import Theorems.hex_0e.hex_42.Thm_GroundTheory_PAdicHodge_TeichLift_ofRad_ofAll_eq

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
theorem _root_.solution (b : T.B) (hb : T.ConvAll b) (σ : Set.Ioo (0 : ℝ) 1) :
    T.tildeOf b hb = T.ofRad σ (T.ofAll b hb σ) := ofRad_ofAll_eq b hb fixRad σ
end GroundTheory.PAdicHodge.TeichLift

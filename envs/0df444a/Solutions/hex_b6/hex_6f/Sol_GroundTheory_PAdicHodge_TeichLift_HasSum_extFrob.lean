-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.HasSum.extFrob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:59:45.059111+00:00
-- url     : https://prove2.me/submissions/7968d3f0-d8dc-45cc-ac38-618b55e3a3b6

import Mathlib
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_ab.hex_d3.Def_GroundTheory_PAdicHodge_ExtRobbaFixedSum
import Theorems.hex_b8.hex_15.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_continuous_extFrob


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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ) {ρ0 : Set.Ioo (0 : ℝ) 1}
variable {T}
namespace GroundTheory.PAdicHodge.TeichLift
namespace HasSum
theorem _root_.solution (F : T.TeichFrob) {ι : Type*} {f : ι → T.RobbaExt ρ0} {s : T.RobbaExt ρ0}
    (hs : HasSum f s) : HasSum (fun i => F.extFrob ρ0 (f i)) (F.extFrob ρ0 s) :=
  hs.map (F.extFrob ρ0) (F.continuous_extFrob ρ0)
end HasSum
end GroundTheory.PAdicHodge.TeichLift

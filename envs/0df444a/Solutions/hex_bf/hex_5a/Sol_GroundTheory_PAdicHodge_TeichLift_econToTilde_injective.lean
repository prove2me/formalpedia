-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.econToTilde_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:22:47.853244+00:00
-- url     : https://prove2.me/submissions/5523707b-0fdd-4022-8129-b43cdc4d5932

import Mathlib
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Theorems.hex_74.hex_fe.Thm_GroundTheory_PAdicHodge_TeichLift_coe_injective_Econ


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
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (ρ0 : Set.Ioo (0 : ℝ) 1) : Function.Injective (T.econToTilde ρ0) :=
  (T.ofRad_injective ρ0).comp (T.coe_injective_Econ (ρ0 := ρ0))
end GroundTheory.PAdicHodge.TeichLift

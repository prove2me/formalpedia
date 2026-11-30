-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichIso.continuous_extMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:19:40.737574+00:00
-- url     : https://prove2.me/submissions/97a70432-a74f-453f-8ba9-ef5b9fab4eed

import Mathlib
import Definitions.hex_89.hex_7e.Def_GroundTheory_PAdicHodge_ExtRobbaOrd
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift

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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichIso
variable {T}
variable (G : T.TeichIso)
variable (ρ0 : Set.Ioo (0 : ℝ) 1)
variable {ρ0}
namespace GroundTheory.PAdicHodge.TeichLift.TeichIso
theorem _root_.solution : Continuous (G.extMap ρ0) := Completion.continuous_map
end GroundTheory.PAdicHodge.TeichLift.TeichIso

-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.mult_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:43:28.082564+00:00
-- url     : https://prove2.me/submissions/2dff6115-e9b9-4f2a-84bb-2dd7fc5cf188

import Mathlib
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Theorems.hex_df.hex_16.Thm_GroundTheory_PAdicHodge_TeichLift_lowIdx_le_highIdx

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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ) {ρ : ℝ}
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (x : T.RobbaExt ρ0) (ρ : ℝ) : 0 ≤ T.mult x ρ :=
  sub_nonneg.2 (T.lowIdx_le_highIdx x ρ)
end GroundTheory.PAdicHodge.TeichLift

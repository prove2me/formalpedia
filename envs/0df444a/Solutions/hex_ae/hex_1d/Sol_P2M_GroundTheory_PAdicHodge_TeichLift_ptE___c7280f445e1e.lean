-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_ptE___c7280f445e1e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:32:28.984881+00:00
-- url     : https://prove2.me/submissions/2b6fe20d-96cb-49e3-aa40-1503c6f35509

import Mathlib
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval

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
  {ξ : T.int} (hξ : T.IsPrimOne ξ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution : T.ptE hξ (ξ : Γ) = 0 := by
  rw [T.ptE_int hξ ξ.2]
  have : T.toUntilt ξ ⟨(ξ : Γ), ξ.2⟩ = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  rw [this, map_zero]
end GroundTheory.PAdicHodge.TeichLift

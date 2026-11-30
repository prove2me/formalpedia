-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.IsUnitTerm.convAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:08:49.982041+00:00
-- url     : https://prove2.me/submissions/894dfe48-a19c-4df0-93ea-e90d87e4b967

import Mathlib
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
import Theorems.hex_08.hex_12.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_convAll__B_zpow_b3247acf8a88
import Theorems.hex_b7.hex_0e.Thm_GroundTheory_PAdicHodge_TeichLift_convAll_algebraMap_of_mem_int
import Theorems.hex_42.hex_1c.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_mul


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
namespace IsUnitTerm
theorem _root_.solution {P : T.B} {i : ℤ} (h : T.IsUnitTerm P i) : T.ConvAll P := by
  obtain ⟨U, hU, -, rfl⟩ := h
  exact (convAll_πB_zpow i).mul (convAll_algebraMap_of_mem_int hU)
end IsUnitTerm
end GroundTheory.PAdicHodge.TeichLift

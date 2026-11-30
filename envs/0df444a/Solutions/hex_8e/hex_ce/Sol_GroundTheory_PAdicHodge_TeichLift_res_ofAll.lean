-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.res_ofAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:48:59.88775+00:00
-- url     : https://prove2.me/submissions/08d1d598-f696-4dbc-963c-271018310165

import Mathlib
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Theorems.hex_c6.hex_4b.Thm_GroundTheory_PAdicHodge_TeichLift_res_coe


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
theorem _root_.solution {b : T.B} (hb : T.ConvAll b) {σ σ' : Set.Ioo (0 : ℝ) 1} (h : (σ' : ℝ) ≤ σ) :
    T.res h (T.ofAll b hb σ) = T.ofAll b hb σ' := by
  rw [ofAll, res_coe]; rfl
end GroundTheory.PAdicHodge.TeichLift

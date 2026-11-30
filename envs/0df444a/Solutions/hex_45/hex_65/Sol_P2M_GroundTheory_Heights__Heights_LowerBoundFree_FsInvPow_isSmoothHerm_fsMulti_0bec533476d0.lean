-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_isSmoothHerm_fsMulti_0bec533476d0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:17:39.626442+00:00
-- url     : https://prove2.me/submissions/699f2b8a-1aa6-49db-a45d-31c04dccbd33

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_8a.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFsInvPow
import Theorems.hex_98.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_Inter_isSmoothHerm_ofMetrics_fs_afa86c0133a5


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.FsInvPow
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FsInvPow
theorem _root_.solution : IsSmoothHerm (GroundTheory.Heights₂.Heights.fsMulti ι) := by
  unfold GroundTheory.Heights₂.Heights.fsMulti
  exact Inter.isSmoothHerm_ofMetrics_fs _
end GroundTheory.Heights₂.Heights.LowerBoundFree.FsInvPow

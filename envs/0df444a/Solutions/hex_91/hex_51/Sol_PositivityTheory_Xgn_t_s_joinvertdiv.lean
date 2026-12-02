-- Prove2me | solution 1 for PositivityTheory.Xgn.t_s_joinvertdiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T02:49:38.662463+00:00
-- url     : https://prove2.me/submissions/301be370-56a4-4c64-8cd4-d4b16e93bb6f

import Mathlib
import Definitions.hex_3f.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsTerTail
import Definitions.hex_23.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinJoinVertDiv
import Definitions.hex_03.hex_78.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSJoinvertdiv
import Theorems.hex_0c.hex_71.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinVerticalDivisor_proof_79a12ebbb597
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
theorem solution : GroundTheory.Heights₂.Heights.NumbersDVR.JoinVerticalDivisor.Statement := by
  first
  | exact P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinVerticalDivisor_proof_79a12ebbb597
  | (intros; exact P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinVerticalDivisor_proof_79a12ebbb597)
  | (apply P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinVerticalDivisor_proof_79a12ebbb597 <;> first | assumption | infer_instance)

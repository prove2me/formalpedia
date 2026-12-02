-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Heights.join_vertical_divisor_statement
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T02:48:14.802442+00:00
-- url     : https://prove2.me/submissions/7d2747cb-59d5-414d-ab43-4c82c96dc405

import Mathlib
import Definitions.hex_3f.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsTerTail
import Definitions.hex_03.hex_78.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSJoinvertdiv
import Definitions.hex_fd.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_JoinVerticalDivisorStatement
import Theorems.hex_0c.hex_71.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinVerticalDivisor_proof_79a12ebbb597
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Heights
theorem solution : GroundTheory.Heights₂.Heights.NumbersDVR.JoinVerticalDivisor.Statement := by
  first
  | exact P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinVerticalDivisor_proof_79a12ebbb597
  | (intros; exact P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinVerticalDivisor_proof_79a12ebbb597)
  | (apply P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinVerticalDivisor_proof_79a12ebbb597 <;> first | assumption | infer_instance)

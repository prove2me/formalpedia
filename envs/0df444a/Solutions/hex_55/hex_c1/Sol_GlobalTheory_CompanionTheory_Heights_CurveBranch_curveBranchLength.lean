-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Heights.CurveBranch.curveBranchLength
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:48:11.474137+00:00
-- url     : https://prove2.me/submissions/32d81a63-1eca-4acd-ba8a-1dc2b641c291

import Mathlib
import Definitions.hex_10.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCurveBranchLength
import Definitions.hex_3a.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_LocalFiniteness_BranchInverseOffHypersurfaceHolds
import Definitions.hex_f1.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BranchNormalisationHoldsStatement
import Definitions.hex_aa.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CurveBranchLengthHolds
import Theorems.hex_58.hex_f1.Thm_GlobalTheory_CompanionTheory_Heights_CurveBranch_curveBranchLength_of_branchNormalisation
import Theorems.hex_bd.hex_eb.Thm_GlobalTheory_T_branch_normalisation_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Heights GlobalTheory.CompanionTheory.Heights.CurveBranch
namespace GlobalTheory.CompanionTheory.Heights.CurveBranch
theorem _root_.solution : GroundTheory.Heights₂.Heights.CurveBranchLength.Statement :=
  curveBranchLength_of_branchNormalisation GlobalTheory.T.branch_normalisation_holds
end GlobalTheory.CompanionTheory.Heights.CurveBranch

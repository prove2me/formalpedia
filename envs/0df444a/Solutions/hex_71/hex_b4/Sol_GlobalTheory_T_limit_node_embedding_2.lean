-- Prove2me | solution 2 for GlobalTheory.T.limit_node_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:00:37.8709+00:00
-- url     : https://prove2.me/submissions/683e4892-e5e8-478f-9b73-10775d036aa0

import Mathlib
import Definitions.hex_69.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitNodeEmbedding
import Definitions.hex_28.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_BlockTypes
import Definitions.hex_be.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitNodeEmbeddingStatement
import Theorems.hex_fa.hex_e1.Thm_GlobalTheory_CompanionTheory_TreeNode_nodeEmb
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
set_option maxHeartbeats 1000000
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5.NodeEmb := by
  first | exact @GlobalTheory.CompanionTheory.TreeNode.nodeEmb | exact GlobalTheory.CompanionTheory.TreeNode.nodeEmb | (intros; apply GlobalTheory.CompanionTheory.TreeNode.nodeEmb <;> assumption)
end _root_.GlobalTheory.T
end PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5

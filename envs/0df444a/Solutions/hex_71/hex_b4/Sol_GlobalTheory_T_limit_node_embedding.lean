-- Prove2me | solution 1 for GlobalTheory.T.limit_node_embedding
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:33:23.045607+00:00
-- url     : https://prove2.me/submissions/bd84fe8c-e943-461f-b3bc-277be82f5a0c

import Mathlib
import Definitions.hex_69.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitNodeEmbedding
import Definitions.hex_28.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_BlockTypes
import Definitions.hex_be.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitNodeEmbeddingStatement
import Theorems.hex_fa.hex_e1.Thm_GlobalTheory_CompanionTheory_TreeNode_nodeEmb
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
theorem solution : PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5.NodeEmb := by
  first | exact @GlobalTheory.CompanionTheory.TreeNode.nodeEmb | exact GlobalTheory.CompanionTheory.TreeNode.nodeEmb | (intros; apply GlobalTheory.CompanionTheory.TreeNode.nodeEmb <;> assumption)

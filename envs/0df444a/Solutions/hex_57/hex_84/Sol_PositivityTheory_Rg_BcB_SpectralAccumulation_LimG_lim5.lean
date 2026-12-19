-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.LimG.lim5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:42:21.550733+00:00
-- url     : https://prove2.me/submissions/0b4e7bb8-9021-421f-8816-b1c99d54bf9e

import Definitions.hex_51.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_LimitOfFiniteDiscrete
import Definitions.hex_ee.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TreeLemmas
import Definitions.hex_41.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitBlockTypesStatement
import Definitions.hex_e5.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitTwistBoundStatement
import Definitions.hex_be.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitNodeEmbeddingStatement
import Definitions.hex_75.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistLimitStatement_Lim5
import Theorems.hex_4c.hex_74.Thm_GlobalTheory_T_limit_block_types
import Theorems.hex_71.hex_b4.Thm_GlobalTheory_T_limit_node_embedding
import Theorems.hex_df.hex_c3.Thm_GlobalTheory_T_limit_twist_bound
import Theorems.hex_af.hex_e4.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Lim5_limit_of_finite_discrete
import Theorems.hex_5a.hex_13.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Trees_treeLemmas


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.LimG
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.LimG
theorem _root_.solution : PositivityTheory.Rg.BcB.SpectralAccumulation.FinDisc → PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5 := fun hFD =>
  PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5.limit_of_finite_discrete hFD GlobalTheory.T.limit_block_types GlobalTheory.T.limit_twist_bound GlobalTheory.T.limit_node_embedding
    PositivityTheory.Rg.BcB.SpectralAccumulation.Trees.treeLemmas.2.2.1 PositivityTheory.Rg.BcB.SpectralAccumulation.Trees.treeLemmas.2.1
    PositivityTheory.Rg.BcB.SpectralAccumulation.Trees.treeLemmas.1
end PositivityTheory.Rg.BcB.SpectralAccumulation.LimG

-- Prove2me | solution 1 for GlobalTheory.T.limit_block_types
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:01:50.784891+00:00
-- url     : https://prove2.me/submissions/1479778b-e0ac-46eb-9857-5476a68f176d

import Mathlib
import Definitions.hex_a1.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitBlockTypes
import Definitions.hex_28.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_BlockTypes
import Definitions.hex_41.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitBlockTypesStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_8f.hex_01.Thm_GlobalTheory_CompanionTheory_LimV_BlockTy_blockTypes
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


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
theorem _root_.solution : PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5.BlockTypes := by
  first | exact @GlobalTheory.CompanionTheory.LimV.BlockTy.blockTypes | exact GlobalTheory.CompanionTheory.LimV.BlockTy.blockTypes | (intros; apply GlobalTheory.CompanionTheory.LimV.BlockTy.blockTypes <;> assumption)
end _root_.GlobalTheory.T
end PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5

-- Prove2me | solution 1 for GlobalTheory.T.e45_final_gluing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:18:00.54633+00:00
-- url     : https://prove2.me/submissions/9bff8ef8-0787-4887-b2c1-a804efbea69f

import Mathlib
import Definitions.hex_b9.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_E45FinalGluing
import Definitions.hex_01.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TreeParts
import Definitions.hex_ad.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_E45FinalGluingStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_6e.hex_3b.Thm_GlobalTheory_CompanionTheory_EGlue_eFinalGlue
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation
set_option maxHeartbeats 1000000
namespace PositivityTheory.Rg.BcB.SpectralAccumulation
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.Rg.BcB.SpectralAccumulation.InfinitesimalCharacterGlue := by
  first | exact @GlobalTheory.CompanionTheory.EGlue.eFinalGlue | exact GlobalTheory.CompanionTheory.EGlue.eFinalGlue | (intros; apply GlobalTheory.CompanionTheory.EGlue.eFinalGlue <;> assumption)
end _root_.GlobalTheory.T
end PositivityTheory.Rg.BcB.SpectralAccumulation

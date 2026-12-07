-- Prove2me | solution 1 for GlobalTheory.T.character_weight_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:38:58.570617+00:00
-- url     : https://prove2.me/submissions/aa9ed1af-c657-46ba-b4c3-ef6f586decab

import Mathlib
import Definitions.hex_6a.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterWeightMap
import Definitions.hex_4a.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_WeylSplitting_WeylSplit
import Definitions.hex_22.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterWeightMapStatement
import Theorems.hex_77.hex_57.Thm_GlobalTheory_CompanionTheory_CharInf_chWMap
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.BCT PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.G2
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ChWMap := by
  first | exact @GlobalTheory.CompanionTheory.CharInf.chWMap | exact GlobalTheory.CompanionTheory.CharInf.chWMap | (intros; apply GlobalTheory.CompanionTheory.CharInf.chWMap <;> assumption)
end _root_.GlobalTheory.T

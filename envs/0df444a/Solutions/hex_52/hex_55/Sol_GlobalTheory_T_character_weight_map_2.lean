-- Prove2me | solution 2 for GlobalTheory.T.character_weight_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:40:52.584862+00:00
-- url     : https://prove2.me/submissions/062afe00-4ab6-43e6-aae7-b42a9b082242

import Mathlib
import Definitions.hex_6a.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterWeightMap
import Definitions.hex_4a.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_WeylSplitting_WeylSplit
import Definitions.hex_22.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterWeightMapStatement
import Theorems.hex_77.hex_57.Thm_GlobalTheory_CompanionTheory_CharInf_chWMap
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
theorem _root_.solution : ChWMap := by
  first
  | exact GlobalTheory.CompanionTheory.CharInf.chWMap
  | (intros; exact GlobalTheory.CompanionTheory.CharInf.chWMap)
  | (apply GlobalTheory.CompanionTheory.CharInf.chWMap <;> first | assumption | infer_instance)

-- Prove2me | solution 1 for GlobalTheory.T.dictionary_depth_pair_standard
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:56:23.605702+00:00
-- url     : https://prove2.me/submissions/7ba8b270-ebe4-45ea-8a4c-b7bd98728d6a

import Mathlib
import Definitions.hex_c9.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DictionaryDepthPairStandard
import Definitions.hex_9c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjPlInvolutive
import Definitions.hex_96.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DictionaryDepthPairStandardStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_67.hex_b2.Thm_GlobalTheory_KerConjMean_pairStdK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.SumSize.OppConj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → (∀ D, GlobalTheory.NormSum.Inp D) → DictK → DepthK → PairStdK := by
  first | exact @GlobalTheory.KerConjMean.pairStdK | exact GlobalTheory.KerConjMean.pairStdK | (intros; apply GlobalTheory.KerConjMean.pairStdK <;> assumption)
end _root_.GlobalTheory.T

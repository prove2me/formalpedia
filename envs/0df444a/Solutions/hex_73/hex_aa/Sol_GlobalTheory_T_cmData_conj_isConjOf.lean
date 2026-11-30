-- Prove2me | solution 1 for GlobalTheory.T.cmData_conj_isConjOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:40:39.648058+00:00
-- url     : https://prove2.me/submissions/bc484cd6-b8ed-4f0d-abd1-ca1805ab73b3

import Mathlib
import Definitions.hex_9f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmDataConjIsConjOf
import Mathlib
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_40.hex_51.Def_Formalism_LocalToGlobal_Divisibility_TuplesLemmas
import Definitions.hex_90.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmDataConjIsConjOfStatement
import Theorems.hex_3b.hex_9b.Thm_GlobalTheory_cmData_sig_isConjOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : CMData F E), IsConjOf hc.sig := by
  first | exact @GlobalTheory.cmData_sig_isConjOf | exact GlobalTheory.cmData_sig_isConjOf | (intros; apply GlobalTheory.cmData_sig_isConjOf <;> assumption)
end _root_.GlobalTheory.T

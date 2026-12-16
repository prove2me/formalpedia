-- Prove2me | solution 1 for GlobalTheory.T.cutoff_bound_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:35:21.506216+00:00
-- url     : https://prove2.me/submissions/47226dc6-6882-4fb8-b625-f5706f6bda88

import Mathlib
import Definitions.hex_8f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffBoundStatement
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_f9.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffBoundStatementStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_5a.hex_b5.Thm_GlobalTheory_CovTop_cut_of_hypotheses
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop GlobalTheory.BigTop
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → Cut := by
  first | exact @GlobalTheory.CovTop.cut_of_hypotheses | exact GlobalTheory.CovTop.cut_of_hypotheses | (intros; apply GlobalTheory.CovTop.cut_of_hypotheses <;> assumption)
end _root_.GlobalTheory.T

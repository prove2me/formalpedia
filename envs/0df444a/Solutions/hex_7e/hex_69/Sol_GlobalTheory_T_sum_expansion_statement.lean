-- Prove2me | solution 1 for GlobalTheory.T.sum_expansion_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:54:37.197849+00:00
-- url     : https://prove2.me/submissions/c040ee6b-1832-4c79-98af-cfd58b80e004

import Mathlib
import Definitions.hex_aa.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumExpansionStatement
import Definitions.hex_36.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SumExpSt
import Definitions.hex_a0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumExpansionStatementStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_c8.hex_51.Thm_GlobalTheory_ExpTie_sumExpSt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : SumExpSt := by
  first | exact @GlobalTheory.ExpTie.sumExpSt | exact GlobalTheory.ExpTie.sumExpSt | (intros; apply GlobalTheory.ExpTie.sumExpSt <;> assumption)
end _root_.GlobalTheory.T

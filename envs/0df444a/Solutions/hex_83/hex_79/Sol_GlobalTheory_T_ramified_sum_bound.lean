-- Prove2me | solution 1 for GlobalTheory.T.ramified_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:47:46.490221+00:00
-- url     : https://prove2.me/submissions/17beefb8-0165-4daf-bfd1-5db4e4b0b182

import Mathlib
import Definitions.hex_96.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedSumsSeventhEstimate
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlaceChoiceLiesOverPair
import Definitions.hex_fc.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedSumsSeventhEstimateStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_d7.hex_bd.Thm_GlobalTheory_BigTop_Fun_ramified_sums_seventh_bound
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField Formalism.L2.Indef Formalism.L2.Indef.Tree GlobalTheory.BigTop GlobalTheory.BigTop.Fun
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : RamifiedSumBound := by
  first | exact @GlobalTheory.BigTop.Fun.ramified_sums_seventh_bound | exact GlobalTheory.BigTop.Fun.ramified_sums_seventh_bound | (intros; apply GlobalTheory.BigTop.Fun.ramified_sums_seventh_bound <;> assumption)
end _root_.GlobalTheory.T

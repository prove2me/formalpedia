-- Prove2me | solution 1 for GlobalTheory.T.polynomial_descent_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:15:35.170018+00:00
-- url     : https://prove2.me/submissions/0160b2f9-89b8-4ef4-bbc4-15e98bbe098b

import Mathlib
import Definitions.hex_83.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDescentEstimate
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlaceChoiceLiesOverPair
import Definitions.hex_31.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDescentEstimateStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_81.hex_49.Thm_GlobalTheory_BigTop_Fun_desPol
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
theorem _root_.solution : DesPol := by
  first | exact @GlobalTheory.BigTop.Fun.desPol | exact GlobalTheory.BigTop.Fun.desPol | (intros; apply GlobalTheory.BigTop.Fun.desPol <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.T.lambda_bound_from_measure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:50:08.086884+00:00
-- url     : https://prove2.me/submissions/d70f948d-fbe4-45f9-8401-33ca0a439a75

import Mathlib
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaBoundFromMeasure
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaBoundFromMeasureStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_20.hex_82.Thm_GlobalTheory_CovTop_LamAll_lam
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
theorem _root_.solution : Hypotheses2 → Gram → Meas → abelian₂ := by
  first | exact @GlobalTheory.CovTop.LamAll.lam | exact GlobalTheory.CovTop.LamAll.lam | (intros; apply GlobalTheory.CovTop.LamAll.lam <;> assumption)
end _root_.GlobalTheory.T

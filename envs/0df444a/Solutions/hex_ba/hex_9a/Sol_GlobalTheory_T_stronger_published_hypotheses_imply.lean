-- Prove2me | solution 1 for GlobalTheory.T.stronger_published_hypotheses_imply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T03:52:40.352737+00:00
-- url     : https://prove2.me/submissions/79c87706-6d3f-41ad-bc8a-f77caac3d65b

import Mathlib
import Definitions.hex_db.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongerPublishedHypothesesImply
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_21.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongerPublishedHypothesesImplyStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_45.hex_6e.Thm_GlobalTheory_CovTop_Hypotheses2_toClassicalTheorems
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
theorem _root_.solution : Hypotheses2 → Hypotheses₂ := by
  first | exact @GlobalTheory.CovTop.Hypotheses2.toClassicalTheorems | exact GlobalTheory.CovTop.Hypotheses2.toClassicalTheorems | (intros; apply GlobalTheory.CovTop.Hypotheses2.toClassicalTheorems <;> assumption)
end _root_.GlobalTheory.T

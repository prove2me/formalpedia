-- Prove2me | solution 1 for GlobalTheory.CovTop.Hypotheses2.toClassicalTheorems
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:46:10.86118+00:00
-- url     : https://prove2.me/submissions/13554477-8353-444c-bf5d-e1b3df8d650e

import Mathlib
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToroidalFlagProportionalityOfGoodChernWeilStatement
import Definitions.hex_db.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongerPublishedHypothesesImply
import Theorems.hex_d5.hex_e9.Thm_GlobalTheory_CovTop_Hypotheses2_toClassicalTheoremsOf
import Theorems.hex_dc.hex_72.Thm_GlobalTheory_T_toroidalFlagProportionality_of_goodChernWeil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CovTop GlobalTheory.BigTop
open GlobalTheory GlobalTheory.CovTop
namespace GlobalTheory.CovTop
namespace Hypotheses2
theorem _root_.solution : Hypotheses2 → Hypotheses₂ := fun h => h.toClassicalTheoremsOf GlobalTheory.T.toroidalFlagProportionality_of_goodChernWeil
end Hypotheses2
end GlobalTheory.CovTop

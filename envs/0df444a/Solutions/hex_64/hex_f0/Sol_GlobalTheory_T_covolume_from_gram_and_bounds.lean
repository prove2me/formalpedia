-- Prove2me | solution 1 for GlobalTheory.T.covolume_from_gram_and_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-11T05:01:23.672129+00:00
-- url     : https://prove2.me/submissions/b209d71d-b23b-4969-ad1c-d6fca4abb650

import Mathlib
import Definitions.hex_f9.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeFromGramAndBounds
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_6a.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeFromGramAndBoundsStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_89.hex_ee.Thm_GlobalTheory_CovTop_Assembly_covolX_of_steps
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
theorem _root_.solution : Gram → Rec → Cut → Bad → abelian₂ → Size → CoreLe → Low → CovolX := by
  first | exact @GlobalTheory.CovTop.Assembly.covolX_of_steps | exact GlobalTheory.CovTop.Assembly.covolX_of_steps | (intros; apply GlobalTheory.CovTop.Assembly.covolX_of_steps <;> assumption)
end _root_.GlobalTheory.T

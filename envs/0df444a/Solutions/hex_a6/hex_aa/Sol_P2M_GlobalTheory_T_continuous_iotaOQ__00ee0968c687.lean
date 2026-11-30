-- Prove2me | solution 1 for P2M_GlobalTheory_T_continuous_iotaOQ__00ee0968c687
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:04:11.101219+00:00
-- url     : https://prove2.me/submissions/99b0d972-7fc3-4379-ad5f-e4dedf30e405

import Mathlib
import Definitions.hex_b2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousIotaOQOfData
import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_c5.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousIotaOQOfDataStatement
import Theorems.hex_5d.hex_fd.Thm_GlobalTheory_CoeffEmbedding_continuous_iotaOQ_of_data


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N) (i : N.Loc), Continuous (iotaOQ N A i) := by
  first | exact @GlobalTheory.CoeffEmbedding.continuous_iotaOQ_of_data | exact GlobalTheory.CoeffEmbedding.continuous_iotaOQ_of_data | (intros; apply GlobalTheory.CoeffEmbedding.continuous_iotaOQ_of_data <;> assumption)
end _root_.GlobalTheory.T

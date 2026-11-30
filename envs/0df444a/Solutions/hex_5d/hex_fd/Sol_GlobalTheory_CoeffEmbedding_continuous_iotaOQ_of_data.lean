-- Prove2me | solution 1 for GlobalTheory.CoeffEmbedding.continuous_iotaOQ_of_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:58:26.836349+00:00
-- url     : https://prove2.me/submissions/6440c6fb-0cec-4137-bc0b-5c383d1b85cd

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_2b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowLeSpan
import Definitions.hex_b2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousIotaOQOfData
import Theorems.hex_e5.hex_50.Thm_GlobalTheory_CoeffEmbedding_continuous_iotaOQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CoeffEmbedding
namespace GlobalTheory.CoeffEmbedding
theorem _root_.solution : ∀ {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
    (N : NData R H what₂) (A : NAut N) (i : N.Loc), Continuous (iotaOQ N A i) :=
  fun {R H what₂} N A i => continuous_iotaOQ R H what₂ N A i
end GlobalTheory.CoeffEmbedding

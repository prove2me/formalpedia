-- Prove2me | solution 1 for GlobalTheory.HypPrimVec.hconj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:07:31.549229+00:00
-- url     : https://prove2.me/submissions/62b09132-adba-4c25-9647-bd1df8f19ffd

import Mathlib
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_09.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIdealCoprimeConjMulEqSpanSingletonStatement
import Definitions.hex_7e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPrimitiveVectorNormNegHyperbolicPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions
open GlobalTheory GlobalTheory.HypPrimVec
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace GlobalTheory.HypPrimVec
theorem _root_.solution (x y : S.V) : star (S.hT x y) = S.hT y x :=
  LinearMap.isSymm_def.mp S.herm x y
end GlobalTheory.HypPrimVec

-- Prove2me | solution 1 for GlobalTheory.ClosureData.baseHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:08:49.465264+00:00
-- url     : https://prove2.me/submissions/9608d58b-6293-448c-844e-36e24a307c90

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
import Definitions.hex_74.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveTraceGaloisData
import Definitions.hex_fd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureOverGenericFibreHartogsStatement
import Definitions.hex_11.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulMemIntegralClosureOverGenericFibreStatement
import Definitions.hex_fc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureZmodTorsorGenericFibreData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ClosureData
open GlobalTheory.LocAcyc GlobalTheory.KeyOriginNoeth
variable {A R D : Type} [CommRing A] [CommRing R] [Algebra A R] [CommRing D]
  [Algebra (GenFib A R) D]
namespace GlobalTheory.ClosureData
theorem _root_.solution (r : R) :
    baseHom A R D r = algebraMap (GenFib A R) D (algebraMap R (GenFib A R) r) := rfl
end GlobalTheory.ClosureData

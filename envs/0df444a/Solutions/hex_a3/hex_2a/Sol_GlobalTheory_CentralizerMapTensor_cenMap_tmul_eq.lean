-- Prove2me | solution 1 for GlobalTheory.CentralizerMapTensor.cenMap_tmul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:28:15.422253+00:00
-- url     : https://prove2.me/submissions/b53d3cf4-9d40-4b53-8b8e-62c613977538

import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_ef.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenMapTmulEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CentralizerMapTensor
namespace GlobalTheory.CentralizerMapTensor
theorem _root_.solution (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (F B : Type) [Field F] [NumberField F] [Ring B]
    [Algebra F B] [Algebra ℚ B] [IsScalarTower ℚ F B] (x : ℚ_[ℓ]) (f : F) :
    GlobalTheory.LKInvGood.cenMap ℓ F B (x ⊗ₜ[ℚ] f) = x ⊗ₜ[ℚ] algebraMap F B f := rfl
end GlobalTheory.CentralizerMapTensor

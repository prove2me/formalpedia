-- Prove2me | solution 1 for P2M_GlobalTheory_KeyOriginTransport_equiv__symm_tmul_one_42fbef2bc9a0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:14:41.755137+00:00
-- url     : https://prove2.me/submissions/4f12926b-acab-422b-896f-40781f3102f0

import Mathlib
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_a6.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomExtTensor
import Definitions.hex_57.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapTmulOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginTransport
open GlobalTheory.KeyOriginBC
variable {K K₁ B DA : Type} [CommRing K] [CommRing K₁] [CommRing B] [CommRing DA] [Algebra K K₁]
  [Algebra B DA] [Algebra B K₁] (γ : B →+* K) (hBK : algebraMap B K₁ = (algebraMap K K₁).comp γ)
namespace GlobalTheory.KeyOriginTransport
theorem _root_.solution (a : K₁) :
    (equiv₂ γ hBK).symm (a ⊗ₜ[B] (1 : DA)) = a ⊗ₜ[K] (1 : BC γ DA) := by
  show bwd₂ γ hBK (a ⊗ₜ[B] (1 : DA)) = _
  rw [bwd₂_tmul, one_tmul_one_bc, mul_one]
end GlobalTheory.KeyOriginTransport

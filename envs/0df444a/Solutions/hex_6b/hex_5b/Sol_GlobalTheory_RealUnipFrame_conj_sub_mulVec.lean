-- Prove2me | solution 1 for GlobalTheory.RealUnipFrame.conj_sub_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T19:12:18.406754+00:00
-- url     : https://prove2.me/submissions/185d5b07-fc11-4a8b-b5d2-00a0ebd9d180

import Mathlib
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_d5.hex_44.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeUnipRad
import Definitions.hex_c7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsFlagUnipotentRealPlaceIffFrameUnipotentRadical

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RealUnipFrame
open Formalism.L2.SG.HidaSetting
variable {n ρ : ℕ}
namespace GlobalTheory.RealUnipFrame
theorem _root_.solution (Q P N : Matrix (Fin n) (Fin n) ℂ) (hPQ : P * Q = 1) (w : Fin n → ℂ) :
    (Q * N * P - 1) *ᵥ (Q *ᵥ w) = Q *ᵥ ((N - 1) *ᵥ w) := by
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hPQ, Matrix.mul_one]
end GlobalTheory.RealUnipFrame

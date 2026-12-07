-- Prove2me | solution 1 for GlobalTheory.LieFock.gram_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:08:51.470012+00:00
-- url     : https://prove2.me/submissions/39e236aa-1b2b-4a71-8246-0ff867a37064

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_e7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtWeilRepRealOneParamAdelicPoint
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLieActionThroughWeylAlgebra
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilDatumGeneratorRealOneParamGroup
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumFockOfThetaSquareIntegrable
import Definitions.hex_1c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulNonsingInvCancelRightGram
import Theorems.hex_b6.hex_d2.Thm_GlobalTheory_LieFock_Jm_mul_self
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieFock
open Matrix GlobalTheory.RealWeil GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
variable {O : Type} [Fintype O] [DecidableEq O] {m n : ℕ}
variable {F G X : Matrix (Fin n) (Fin n) ℂ} {ε : Fin n → Bool}
namespace GlobalTheory.LieFock
theorem _root_.solution (hF : IsUnit F.det) (hG : Fᴴ * Formalism.REAL.Jm ε * F = G) :
    G * (F⁻¹ * Formalism.REAL.Jm ε * (F⁻¹)ᴴ) = 1 := by
  rw [← hG, Matrix.mul_assoc F⁻¹, Matrix.mul_assoc _ F, mul_nonsing_inv_cancel_left _ _ hF, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Formalism.REAL.Jm ε), Jm_mul_self, Matrix.one_mul, ← conjTranspose_mul, nonsing_inv_mul _ hF,
    conjTranspose_one]
end GlobalTheory.LieFock

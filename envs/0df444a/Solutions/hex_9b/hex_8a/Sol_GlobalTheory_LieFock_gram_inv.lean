-- Prove2me | solution 1 for GlobalTheory.LieFock.gram_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:33:18.351092+00:00
-- url     : https://prove2.me/submissions/80c159db-ebdc-4a3e-87e7-7985e749f2d9

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_e7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtWeilRepRealOneParamAdelicPoint
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLieActionThroughWeylAlgebra
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilDatumGeneratorRealOneParamGroup
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumFockOfThetaSquareIntegrable
import Definitions.hex_1c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulNonsingInvCancelRightGram
import Theorems.hex_bc.hex_6e.Thm_GlobalTheory_LieFock_gram_mul
import Theorems.hex_34.hex_2b.Thm_Formalism_L2_Pj_gram_mul
import Theorems.hex_9b.hex_98.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_gram_mul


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
theorem _root_.solution (hF : IsUnit F.det) (hG : Fᴴ * Formalism.REAL.Jm ε * F = G) : F * G⁻¹ * Fᴴ = Formalism.REAL.Jm ε := by
  rw [inv_eq_right_inv (gram_mul hF hG), ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hF, Matrix.one_mul,
    Matrix.mul_assoc, ← conjTranspose_mul, mul_nonsing_inv _ hF, conjTranspose_one, Matrix.mul_one]
end GlobalTheory.LieFock

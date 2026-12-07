-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac.modulus_tinv_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:35:13.664555+00:00
-- url     : https://prove2.me/submissions/101c16e3-d146-48f4-911e-455d8c47518a

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
import Definitions.hex_f2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierWeylTransposeInverse
import Theorems.hex_a5.hex_a2.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Jac_modulus_inv_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac
open scoped NNReal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac
theorem _root_.solution (h : GL (Fin 2) F) :
    modulus ((tinv h).val).det = (modulus (h.val).det)⁻¹ := by
  show modulus ((h⁻¹ : GL (Fin 2) F).valᵀ).det = _
  rw [Matrix.det_transpose, modulus_inv_det]
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac

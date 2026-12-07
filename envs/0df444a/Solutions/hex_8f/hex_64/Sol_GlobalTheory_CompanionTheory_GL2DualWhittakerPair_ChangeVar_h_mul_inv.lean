-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2DualWhittakerPair.ChangeVar.h_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:34:36.201525+00:00
-- url     : https://prove2.me/submissions/34065513-5f6e-4588-9167-b1aca73ad35f

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_01.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationFourthHypothesis
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_7e.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualChangeOfVariablesIdentities
import Theorems.hex_03.hex_48.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_ChangeVar_weyl_mul_weyl
import Theorems.hex_b0.hex_bc.Thm_P2M_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_ChangeVar_tinv_one__1e752736a1e4
import Theorems.hex_1a.hex_33.Thm_P2M_GlobalTheory_CompanionTheory_GL2LocalData_tinv_mul__fbf349d4b8c9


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.ChangeVar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GL2DualWhittakerPair.ChangeVar
theorem _root_.solution (h z : GL (Fin 2) F) :
    h * (tinv z⁻¹ * w2 * h)⁻¹ = w2 * tinv z := by
  have h1 : tinv z⁻¹ * tinv z = 1 := by
    rw [← GlobalTheory.CompanionTheory.GL2LocalData.tinv_mul', inv_mul_cancel, tinv_one']
  have hi : (tinv z⁻¹)⁻¹ = tinv z := inv_eq_of_mul_eq_one_right h1
  have hw : (w2 : GL (Fin 2) F)⁻¹ = w2 := inv_eq_of_mul_eq_one_left weyl_mul_weyl
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, hi, hw]
  group
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair.ChangeVar

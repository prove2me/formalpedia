-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2DualWhittakerPair.ChangeVar.dual_whittaker_long_weyl_transpose_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:05:13.246922+00:00
-- url     : https://prove2.me/submissions/88c6e7a3-c6b6-40ca-9530-1b3db703815e

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_01.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationFourthHypothesis
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_7e.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualChangeOfVariablesIdentities
import Theorems.hex_03.hex_48.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_ChangeVar_weyl_mul_weyl
import Theorems.hex_e9.hex_00.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_ChangeVar_transposeInv_weyl
import Theorems.hex_95.hex_d6.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_ChangeVar_tinv_tinv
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
theorem _root_.solution (W₀ : GL (Fin 2) F → ℂ) (z : GL (Fin 2) F) :
    dW2 W₀ (w2 * tinv z) = W₀ z := by
  change W₀ (w2 * tinv (w2 * tinv z)) = W₀ z
  rw [GlobalTheory.CompanionTheory.GL2LocalData.tinv_mul', transposeInv_weyl, tinv_tinv, ← mul_assoc, weyl_mul_weyl, one_mul]
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair.ChangeVar

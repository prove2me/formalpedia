-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GJHaar.rho_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:36:26.360589+00:00
-- url     : https://prove2.me/submissions/34f1ffa2-5027-4901-ba0a-9f9675bad861

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Theorems.hex_d1.hex_79.Thm_GlobalTheory_CompanionTheory_GJHaar_rho_eq
import Theorems.hex_9e.hex_eb.Thm_GlobalTheory_CompanionTheory_GJHaar_g_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJHaar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GJHaar
theorem _root_.solution (x : F) (y : Fˣ) {r : Fin 2 → F} (h : r 1 ≠ 0) :
    rho (uni2 x * dg2 y 1 * hr r : GL (Fin 2) F) = ENNReal.ofReal ((modulus (y : F) : ℝ) ^ (-2 : ℤ)) := by
  rw [rho_eq, g_val x y h, Matrix.det_fin_two_of]
  have : ((y : F) / r 1 + x * r 0) * r 1 - x * r 1 * r 0 = y := by
    field_simp
    ring
  rw [this, ← ENNReal.ofReal_coe_nnreal]
  congr 1
end GlobalTheory.CompanionTheory.GJHaar

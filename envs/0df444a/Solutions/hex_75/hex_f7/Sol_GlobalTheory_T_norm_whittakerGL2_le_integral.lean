-- Prove2me | solution 1 for GlobalTheory.T.norm_whittakerGL2_le_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:15:42.800459+00:00
-- url     : https://prove2.me/submissions/48b669c6-7bae-49c7-82ef-325d39fca60c

import Mathlib
import Definitions.hex_97.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerGL2LeIntegral
import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_07.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerGL2LeIntegralStatement
import Theorems.hex_42.hex_84.Thm_GlobalTheory_CompanionTheory_GodementFE_norm_whittakerGL2_triangular_le
import Theorems.hex_ab.hex_22.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_vecMul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : ℕ) (f f' : SchwartzMap (Fin 2 → ℂ) ℂ) (κ : Matrix (Fin 2) (Fin 2) ℂ) (A B D : ℂ),
    A ≠ 0 → D ≠ 0 → ‖κ.det‖ = 1 → (∀ v, f' v = f (Matrix.vecMul v κ)) →
    ‖W2 k f (!![A, B; 0, D] * κ)‖ ≤
      ‖A‖ * ‖D‖⁻¹ * ∫ t : ℂ, (‖t‖ ^ 2)⁻¹ * ‖sF f' (t * A) (t * D)⁻¹‖ := by
  first | exact @GlobalTheory.CompanionTheory.GodementFE.norm_whittakerGL2_triangular_le | exact GlobalTheory.CompanionTheory.GodementFE.norm_whittakerGL2_triangular_le | (intros; apply GlobalTheory.CompanionTheory.GodementFE.norm_whittakerGL2_triangular_le <;> assumption)
end _root_.GlobalTheory.T

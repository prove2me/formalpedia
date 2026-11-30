-- Prove2me | solution 1 for UpperTheory.Esk.DiagonalTermsContribution.diag_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:18:23.163623+00:00
-- url     : https://prove2.me/submissions/62615ad2-9126-457e-a5ab-e608a7de3d8e

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_12.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalTermsContributionProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.DiagonalTermsContribution
open UpperTheory.Esk
namespace UpperTheory.Esk.DiagonalTermsContribution
theorem _root_.solution (g : GL (Fin 2) ℝ) (M Dm : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0)
    (hgM : (g : Matrix (Fin 2) (Fin 2) ℝ) * M = M * Dm) (h1 : Dm 0 1 = 0) (h2 : Dm 1 0 = 0) (h3 : Dm 0 0 ≠ Dm 1 1) :
    ∃ g0 : GL (Fin 2) ℝ, (g0⁻¹ * g * g0) 0 1 = 0 ∧ (g0⁻¹ * g * g0) 1 0 = 0 ∧ (g0⁻¹ * g * g0) 0 0 ≠ (g0⁻¹ * g * g0) 1 1 := by
  set g0 := Matrix.GeneralLinearGroup.mkOfDetNeZero M hM
  have hv : (g0 : Matrix (Fin 2) (Fin 2) ℝ) = M := rfl
  have e : ((g0⁻¹ * g * g0 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = Dm := by
    rw [Units.val_mul, Units.val_mul, mul_assoc, hv, hgM, ← mul_assoc, ← hv, Units.inv_mul, one_mul]
  refine ⟨g0, ?_, ?_, ?_⟩ <;> rw [e] <;> assumption
end UpperTheory.Esk.DiagonalTermsContribution

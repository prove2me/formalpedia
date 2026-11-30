-- Prove2me | solution 1 for UpperTheory.Esk.DiagonalTermsContribution.equiv_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:30:40.936688+00:00
-- url     : https://prove2.me/submissions/37f9fc7c-98ea-43e8-a52f-b1e26604e1af

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_12.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalTermsContributionProof
import Theorems.hex_6d.hex_a9.Thm_UpperTheory_Esk_DiagonalTermsContribution_diag_smul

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
theorem _root_.solution (g0 m : GL (Fin 2) ℝ) (h01 : (g0⁻¹ * m * g0) 0 1 = 0) (h10 : (g0⁻¹ * m * g0) 1 0 = 0) (w : P) :
    fpr g0 (m • w) = m • fpr g0 w := by
  have e1 : g0⁻¹ • (m • w) = (g0⁻¹ * m * g0) • (g0⁻¹ • w) := by
    rw [smul_smul, smul_smul]; congr 1; group
  have e2 : m • fpr g0 w = g0 • ((g0⁻¹ * m * g0) • pt 0 (yco g0 w).1 (yco g0 w).2) := by
    rw [fpr, smul_smul, smul_smul]; congr 1; group
  rw [e2, fpr]
  congr 1
  apply Subtype.ext
  rw [diag_smul _ h01 h10]
  show (((g0⁻¹ • (m • w)).1.im : ℝ) : ℂ) * (((0 : ℝ) : ℂ) + Complex.I) = _ * ((((g0⁻¹ • w).1.im : ℝ) : ℂ) * (((0 : ℝ) : ℂ) + Complex.I))
  rw [e1, diag_smul _ h01 h10, Complex.im_ofReal_mul]
  push_cast
  ring
end UpperTheory.Esk.DiagonalTermsContribution

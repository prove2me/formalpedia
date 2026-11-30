-- Prove2me | solution 1 for UpperTheory.Esk.DiagonalTermsContribution.comm_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:12:18.797483+00:00
-- url     : https://prove2.me/submissions/4fd0027b-43ee-4758-a3c9-c199f6fb9f68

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
theorem _root_.solution (m d : GL (Fin 2) ℝ) (h1 : d 0 1 = 0) (h2 : d 1 0 = 0) (h3 : d 0 0 ≠ d 1 1)
    (h : m * d = d * m) : m 0 1 = 0 ∧ m 1 0 = 0 := by
  have a1 := congrArg (fun x : GL (Fin 2) ℝ => (x : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h
  have a2 := congrArg (fun x : GL (Fin 2) ℝ => (x : Matrix (Fin 2) (Fin 2) ℝ) 1 0) h
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h1, h2] at a1 a2
  constructor
  · have : m 0 1 * (d 1 1 - d 0 0) = 0 := by linear_combination a1
    rcases mul_eq_zero.1 this with e | e
    · exact e
    · exact absurd (sub_eq_zero.1 e).symm h3
  · have : m 1 0 * (d 0 0 - d 1 1) = 0 := by linear_combination a2
    rcases mul_eq_zero.1 this with e | e
    · exact e
    · exact absurd (sub_eq_zero.1 e) h3
end UpperTheory.Esk.DiagonalTermsContribution

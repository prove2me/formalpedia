-- Prove2me | solution 1 for UpperTheory.Esk.DiagonalTermsContribution.diag_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:18:27.177387+00:00
-- url     : https://prove2.me/submissions/6fa679a7-39d1-46d0-94a8-fb00d9e48692

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_12.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalTermsContributionProof
import Theorems.hex_05.hex_b5.Thm_UpperTheory_Esk_coe_smul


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
theorem _root_.solution (g : GL (Fin 2) ℝ) (hb : g 0 1 = 0) (hc : g 1 0 = 0) (z : P) :
    (g • z).1 = ((g 0 0 / g 1 1 : ℝ) : ℂ) * z.1 := by
  have hd : g 1 1 ≠ 0 := by
    intro h; apply g.det_ne_zero; rw [det_eq, hb, h]; ring
  have hd' : ((g 1 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd
  rw [coe_smul]
  simp only [num, den, hb, hc, Complex.ofReal_zero, zero_mul, add_zero, zero_add, Complex.ofReal_div]
  field_simp
end UpperTheory.Esk.DiagonalTermsContribution

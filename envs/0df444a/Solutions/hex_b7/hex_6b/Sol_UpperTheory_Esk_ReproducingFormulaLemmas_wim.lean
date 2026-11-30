-- Prove2me | solution 1 for UpperTheory.Esk.ReproducingFormulaLemmas.wim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:14:30.760952+00:00
-- url     : https://prove2.me/submissions/281ef8c0-7474-413f-9cf4-80111c42eab8

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_31.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExtendMatrixByIdentityAlongIndicesMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Real
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ReproducingFormulaLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.ReproducingFormulaLemmas
theorem _root_.solution (s : ℂ) :
    (Complex.I * (1 + s) / (1 - s)).im = (1 - Complex.normSq s) / Complex.normSq (1 - s) := by
  rw [Complex.div_im, Complex.normSq_apply s]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im]
  ring
end UpperTheory.Esk.ReproducingFormulaLemmas

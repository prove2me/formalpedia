-- Prove2me | solution 1 for UpperTheory.Esk.CayleyTransform.injOn_cay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:10:58.825109+00:00
-- url     : https://prove2.me/submissions/43dcae02-0394-4231-8988-de80da5539de

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_ee.hex_e3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_CayleyTransformProof
import Theorems.hex_3d.hex_3b.Thm_UpperTheory_Esk_CayleyTransform_ne_one_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Complex Metric
open scoped ComplexConjugate Real
open UpperTheory UpperTheory.Esk UpperTheory.Esk.CayleyTransform
namespace UpperTheory.Esk.CayleyTransform
theorem _root_.solution : InjOn cay (ball (0 : ℂ) 1) := by
  intro a ha b hb hab
  have h1 : 1 - a ≠ 0 := sub_ne_zero.2 (ne_one_of_mem a ha).symm
  have h2 : 1 - b ≠ 0 := sub_ne_zero.2 (ne_one_of_mem b hb).symm
  simp only [cay] at hab
  rw [div_eq_div_iff h1 h2] at hab
  have : Complex.I * (2 * (a - b)) = 0 := by linear_combination hab
  simpa [sub_eq_zero] using this
end UpperTheory.Esk.CayleyTransform

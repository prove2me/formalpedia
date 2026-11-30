-- Prove2me | solution 1 for GlobalTheory.GenericForm.polyEquiv_genForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:04:45.33485+00:00
-- url     : https://prove2.me/submissions/42471f2b-66d8-4d51-8279-265d2032d811

import Mathlib
import Definitions.hex_c6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsWeaklyRegularMapCAppendMapLinForm
import Definitions.hex_92.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericLinearFormPrime
import Theorems.hex_91.hex_12.Thm_GlobalTheory_GenericForm_polyEquiv_X_tmul
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk



set_option autoImplicit false
open MvPolynomial TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GenericForm
variable (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] (N : ℕ)
variable {k A N}
namespace GlobalTheory.GenericForm
theorem _root_.solution (a : Fin N → A) :
    polyEquiv k A N (genForm (k := k) a) = linForm a () := by
  simp [genForm, linForm, map_sum, polyEquiv_X_tmul]
end GlobalTheory.GenericForm

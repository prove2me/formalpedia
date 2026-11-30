-- Prove2me | solution 1 for UpperTheory.Esk.ExponentialSlopeDerivatives.conj_inj
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:27:43.983525+00:00
-- url     : https://prove2.me/submissions/ba06ba2f-917e-479c-ab42-fd673b91482d

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_45.hex_27.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfMult
import Mathlib.Tactic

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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ExponentialSlopeDerivatives
variable {F I Gf : Type} [Field F] [Group Gf] (D : Dat F I Gf)
theorem _root_.solution (g : PG F) : Function.Injective (fun γ : PG F => g * γ * g⁻¹)  := by
  intro a b h
  exact mul_left_cancel (mul_right_cancel h)


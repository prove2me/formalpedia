-- Prove2me | solution 1 for UpperTheory.Esk.HeightsOnQuotientLemmas.meas_ht
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:38:16.990973+00:00
-- url     : https://prove2.me/submissions/ca9986d5-119d-40a8-a992-dff90e4d353d

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof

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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.HeightsOnQuotientLemmas
theorem _root_.solution (s : Fin 2 → F) (x : Gf) : Measurable fun z : D.Xs => D.Ht s z x := by
  unfold Dat.Ht
  refine Measurable.mul_const (Finset.measurable_prod _ fun v _ => ?_) _
  have hz : Measurable fun z : D.Xs => (z v).1 :=
    measurable_subtype_coe.comp (measurable_pi_apply (X := fun _ : I => P) v)
  exact (continuous_abs.measurable.comp (Complex.measurable_im.comp hz)).div
    (((measurable_const.mul hz).add measurable_const).norm.pow_const 2)
end UpperTheory.Esk.HeightsOnQuotientLemmas

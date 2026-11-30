-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.nrm_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:25:13.473217+00:00
-- url     : https://prove2.me/submissions/1d74196a-64ce-45b4-91cc-795239c46b82

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelLevelTransform
open UpperTheory.Esk Classical
set_option linter.unusedSectionVars false
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelLevelTransform
theorem _root_.solution (k : I → ℕ) : Continuous (nrm k : X I → ℝ) := by
  unfold nrm
  refine continuous_finsetProd _ fun v _ => ?_
  exact (continuous_abs.comp (Complex.continuous_im.comp (continuous_subtype_val.comp (continuous_apply v)))).rpow_const
    fun _ => Or.inr (by positivity)
end UpperTheory.Esk.KernelLevelTransform

-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.cst_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:36:49.471459+00:00
-- url     : https://prove2.me/submissions/595666eb-5e71-4e50-ab5c-9ecb9b2d1c71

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
theorem _root_.solution (k : I → ℕ) (hk : ∀ v, 1 ≤ k v) : 0 ≤ cst k := by
  refine Finset.prod_nonneg fun v _ => div_nonneg ?_ (by positivity)
  have : (1 : ℝ) ≤ k v := by exact_mod_cast hk v
  linarith
end UpperTheory.Esk.KernelLevelTransform

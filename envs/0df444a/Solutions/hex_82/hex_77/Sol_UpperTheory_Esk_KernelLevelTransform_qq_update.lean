-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.qq_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:14:24.104714+00:00
-- url     : https://prove2.me/submissions/4c4d89b4-d9d6-4a43-bbda-53ed0bdb176e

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
theorem _root_.solution (k : I → ℕ) (z w : X I) (v : I) (t : P) :
    qq k (Function.update z v t) w = (∏ u ∈ Finset.univ.erase v, q1 (k u) (z u) (w u)) * q1 (k v) t (w v) := by
  unfold qq
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun u hu => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
end UpperTheory.Esk.KernelLevelTransform

-- Prove2me | solution 1 for UpperTheory.Esk.KernelInverseSymmetry.Kap_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:37:32.126654+00:00
-- url     : https://prove2.me/submissions/7649f89c-43a4-4c52-ade8-f9669750c363

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_89.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelInverseSymmetry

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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelInverseSymmetry
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelInverseSymmetry
theorem _root_.solution (hBc : B1c) (k : I → ℕ) (z w : X I) : Kap k z w = Kap k w z := by
  obtain ⟨hsym, -⟩ := hBc
  unfold Kap
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [(hsym _ _).2.2]
end UpperTheory.Esk.KernelInverseSymmetry

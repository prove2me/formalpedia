-- Prove2me | solution 1 for UpperTheory.Esk.HyperbolicTermsContribution.vecMul_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:16:22.902803+00:00
-- url     : https://prove2.me/submissions/54943f91-aa68-4228-99ca-0afccc718749

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_4b.hex_a1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfFhyp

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
open scoped ENNReal NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HyperbolicTermsContribution
open UpperTheory.Esk
namespace UpperTheory.Esk.HyperbolicTermsContribution
theorem _root_.solution {F : Type} [Field F] (s : Fin 2 → F) (hs : s ≠ 0) (δ : GL (Fin 2) F) : s ᵥ* δ.val ≠ 0 := by
  intro h
  apply hs
  have h2 := congrArg (fun v => v ᵥ* (δ⁻¹ : GL (Fin 2) F).val) h
  simpa [Matrix.vecMul_vecMul] using h2
end UpperTheory.Esk.HyperbolicTermsContribution

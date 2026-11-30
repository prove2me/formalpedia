-- Prove2me | solution 1 for UpperTheory.Esk.KernelTermsInvariantLemmas.r_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:31.665811+00:00
-- url     : https://prove2.me/submissions/87f0a01b-cdf2-4abf-95ed-f3a8151771f5

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_e6.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelTermsInvariantBoundedProof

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
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.KernelTermsInvariantLemmas
variable {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelTermsInvariantLemmas
theorem _root_.solution (v : I) (γ : GL (Fin 2) F) (i j : Fin 2) : D.r v γ i j = D.σ v (γ i j) := rfl
end UpperTheory.Esk.KernelTermsInvariantLemmas

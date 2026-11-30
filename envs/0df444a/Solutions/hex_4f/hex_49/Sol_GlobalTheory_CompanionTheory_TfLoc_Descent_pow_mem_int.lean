-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TfLoc.Descent.pow_mem_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:27:32.811852+00:00
-- url     : https://prove2.me/submissions/eb6968fd-8a50-412a-862c-ef1a155eb567

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_53.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedExtensionIntegralBasis
import Definitions.hex_44.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeThirdProperty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TfLoc GlobalTheory.CompanionTheory.TfLoc.Descent
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
namespace GlobalTheory.CompanionTheory.TfLoc.Descent
theorem _root_.solution [ValuativeRel E] (σ : E ≃ₐ[k] E) (hint : ∀ x ∈ intO E, σ x ∈ intO E) (j : ℕ) :
    ∀ x ∈ intO E, (σ ^ j) x ∈ intO E := by
  induction j with
  | zero => intro x hx; simpa using hx
  | succ j ih =>
    intro x hx
    rw [pow_succ', AlgEquiv.mul_apply]
    exact hint _ (ih x hx)
end GlobalTheory.CompanionTheory.TfLoc.Descent

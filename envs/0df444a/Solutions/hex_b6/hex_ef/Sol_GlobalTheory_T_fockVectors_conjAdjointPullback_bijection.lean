-- Prove2me | solution 1 for GlobalTheory.T.fockVectors_conjAdjointPullback_bijection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:24:58.824133+00:00
-- url     : https://prove2.me/submissions/752fe5b6-069c-48ca-bd13-33a3186e7cf5

import Mathlib
import Definitions.hex_46.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsConjAdjointPullbackBijection
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsConjAdjointPullbackBijectionStatement
import Theorems.hex_57.hex_70.Thm_GlobalTheory_FockAdjoint_fock_dag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D), IsStdChar D ψ (-1) → IsInfFam θ → ∀ (S T : HSp D) (A : Fr S) (B : Fr T), ∃ j : PolF D T.rank S.rank ≃+ PolF D S.rank T.rank, (∀ (c : ℂ) P, j (c • P) = starRingEnd ℂ c • j P) ∧ ∀ f, IsVacF ψ θ A B f → IsVacF ψ θ B A (dag S T f) ∧ ∀ P, ptF ψ θ B A (dag S T f) (j P) = dag S T (ptF ψ θ A B f P) := by
  first | exact @GlobalTheory.FockAdjoint.fock_dag | exact GlobalTheory.FockAdjoint.fock_dag | (intros; apply GlobalTheory.FockAdjoint.fock_dag <;> assumption)
end _root_.GlobalTheory.T

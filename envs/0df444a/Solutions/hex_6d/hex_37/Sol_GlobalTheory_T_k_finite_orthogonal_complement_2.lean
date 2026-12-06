-- Prove2me | solution 2 for GlobalTheory.T.k_finite_orthogonal_complement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T23:25:24.230899+00:00
-- url     : https://prove2.me/submissions/2af415b7-fc6e-43d5-89a0-7f16841dc91c

import Mathlib
import Definitions.hex_fb.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KFiniteOrthogonalComplement
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_8c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KFiniteOrthogonalComplementStatement
import Theorems.hex_4d.hex_4c.Thm_GlobalTheory_exists_kFin_orthogonal_of_ne_kFinVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsAdmRep ε ρ → ∀ Z : Submodule ℂ H, Z ≤ kFinVec ε ρ → IsKStableOn ε ρ Z → Z ≠ kFinVec ε ρ → ∃ a : H, a ≠ 0 ∧ IsKFin ε ρ a ∧ ∀ z ∈ Z, ⟪a, z⟫_ℂ = 0 := by
  first | exact @GlobalTheory.exists_kFin_orthogonal_of_ne_kFinVec | exact GlobalTheory.exists_kFin_orthogonal_of_ne_kFinVec | (intros; apply GlobalTheory.exists_kFin_orthogonal_of_ne_kFinVec <;> assumption)
end _root_.GlobalTheory.T

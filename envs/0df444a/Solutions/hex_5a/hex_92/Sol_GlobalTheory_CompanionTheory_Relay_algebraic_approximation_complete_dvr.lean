-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Relay.algebraic_approximation_complete_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:12:25.354129+00:00
-- url     : https://prove2.me/submissions/a5f216e2-a4df-4214-906a-ba0ddb6aefe4

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_57.hex_0a.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_AlgebraicApproximationValued
import Definitions.hex_56.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicApproximationCompleteDvr
import Theorems.hex_d3.hex_4a.Thm_ModelDimension_algebraic_approximation_valued


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Pj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.CompanionTheory.Relay
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (R : Type) [CommRing R] [IsDomain R] [Algebra F R] [Algebra.Smooth F R] (T : CDVR), T.FinRes → ∀ (io : F →+* T.Fr) (ψ : R →+* T.Fr), ψ.comp (algebraMap F R) = io → ∀ (S : Finset R) (n : ℕ) (g : R), g ≠ 0 → ∃ ψ' : R →+* T.Fr, ψ'.comp (algebraMap F R) = io ∧ (∀ x, IsAlgebraic ℤ (ψ' x)) ∧ (∀ s ∈ S, ψ' s = ψ s ∨ (n : ℤ) ≤ vV T.V (ψ' s - ψ s)) ∧ ψ' g ≠ 0 := by
  first | exact @ModelDimension.algebraic_approximation_valued | exact ModelDimension.algebraic_approximation_valued
end _root_.GlobalTheory.CompanionTheory.Relay

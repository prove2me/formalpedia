-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.Mu.reps_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:31:16.438438+00:00
-- url     : https://prove2.me/submissions/c658cc00-17b7-465f-a165-aeaa35b39167

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_d0.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RepsProd
import Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
import Theorems.hex_aa.hex_55.Thm_UpperTheory_Reformulated_B_P9_reps_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Mu
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Sesq V} {α : V → ℂ} {Λ₁ Λ₂ Λ₃ : AddSubgroup V}
namespace Formalism.L2.PairingIndexBounds.Eq.Mu
theorem _root_.solution {M Λ : AddSubgroup V} (p : V →+ V) (hpp : ∀ x, p (p x) = p x) (hpΛ : ∀ x ∈ Λ, p x ∈ Λ)
    (hpM : ∀ x ∈ M, p x ∈ M) {A B : Finset V} (hA : IsReps M (partP p Λ) A) (hB : IsReps M (partQ p Λ) B) :
    IsReps M Λ ((A ×ˢ B).image fun w => w.1 + w.2) :=
  _root_.UpperTheory.Reformulated.B.P9.reps_prod p hpp hpΛ hpM hA hB
end Formalism.L2.PairingIndexBounds.Eq.Mu

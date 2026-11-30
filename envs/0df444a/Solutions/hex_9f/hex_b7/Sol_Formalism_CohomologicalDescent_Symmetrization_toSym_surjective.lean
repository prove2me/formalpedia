-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.toSym_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:44:02.796105+00:00
-- url     : https://prove2.me/submissions/8aa12e09-f8be-42bd-ab00-cb7dbc972272

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_b0.hex_eb.Thm_Formalism_CohomologicalDescent_Symmetrization_content_surjective
import Theorems.hex_45.hex_7b.Thm_Formalism_CohomologicalDescent_Symmetrization_toSym_single_eq_single_content

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] [DecidableEq R] [DecidableEq P] [Fintype R]
  [Fintype P] {n : ℕ}
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution : Function.Surjective (toSym k : Tens R P M n →ₗ[k] (Sym (R × P) n → M)) := by
  intro y
  refine ⟨∑ m, Pi.single (Function.surjInv content_surjective m) (y m), ?_⟩
  rw [map_sum]
  simp only [toSym_single_eq_single_content, Function.surjInv_eq]
  funext m
  simp [Finset.sum_apply, Pi.single_apply]
end Formalism.CohomologicalDescent.Symmetrization

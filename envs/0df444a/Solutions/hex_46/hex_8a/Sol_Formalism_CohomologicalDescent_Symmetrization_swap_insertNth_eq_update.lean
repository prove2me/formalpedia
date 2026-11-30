-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.swap_insertNth_eq_update
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:21:06.426285+00:00
-- url     : https://prove2.me/submissions/de8736c5-bf66-48d9-968d-89c9ac6120d3

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable (k : Type*) {R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
variable [DecidableEq R] [DecidableEq P]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (s : Fin (n + 1)) (t : Fin n) (v : R × P) (g : Fin n → R × P) :
    (fun x => (((s.insertNth v g : Fin (n + 1) → R × P) (Equiv.swap (s.succAbove t) s x)).1,
      ((s.insertNth v g : Fin (n + 1) → R × P) x).2)) =
      (s.insertNth ((g t).1, v.2) (Function.update g t (v.1, (g t).2)) : Fin (n + 1) → R × P) := by
  funext x
  rcases Fin.eq_self_or_eq_succAbove s x with h | ⟨y, h⟩
  · rw [h]
    simp
  · rw [h]
    by_cases hy : y = t
    · rw [hy]
      simp
    · have h1 : s.succAbove y ≠ s.succAbove t := fun e => hy (Fin.succAbove_right_injective e)
      have h2 : s.succAbove y ≠ s := Fin.succAbove_ne s y
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp [hy]
end Formalism.CohomologicalDescent.Symmetrization

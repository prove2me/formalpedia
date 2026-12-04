-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.symMap_firstPositionRemainder_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:20:36.503237+00:00
-- url     : https://prove2.me/submissions/512c86cf-4177-488c-9445-68180af053e0

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_f2.hex_94.Thm_Formalism_CohomologicalDescent_Symmetrization_contraction_remainder_eq
import Theorems.hex_90.hex_b1.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_swap_contraction_eq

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
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R] (S : HidaSetting k V P R)
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (n : ℕ) (v0 : R × P) (z : Tens R P S.W (n + 1)) :
    S.mu n (firstPositionRemainder S n v0 z) = S.mu n (leviRemainder S n v0 z) := by
  rw [contraction_remainder_eq]
  unfold firstPositionRemainder
  simp only [map_sub, map_sum, map_add, Finset.sum_add_distrib]
  have h : ∀ t : Fin n, S.mu n (flippedLetterTerm S n v0 z t) =
      S.mu n (contr k t.succ v0 (permY k (Equiv.swap 0 t.succ) z)) := by
    cases n with
    | zero => intro t; exact t.elim0
    | succ m => intro t; exact symMap_swap_contraction_eq S m v0 z t
  simp_rw [h]
  abel
end Formalism.CohomologicalDescent.Symmetrization

-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.symMap_firstPositionRemainder_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T05:28:07.698342+00:00
-- url     : https://prove2.me/submissions/1babddc8-0edc-4a15-965e-a25fc09fc660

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

theorem solution (n : ℕ) (v0 : R × P) (z : Tens R P S.W (n + 1)) :
    S.mu n (firstPositionRemainder S n v0 z) = S.mu n (leviRemainder S n v0 z) := by
  rw [contraction_remainder_eq]
  cases n with
  | zero => simp [firstPositionRemainder]
  | succ m =>
    simp only [firstPositionRemainder, map_sub, map_sum, map_add, symMap_swap_contraction_eq,
      Finset.sum_add_distrib]
    abel


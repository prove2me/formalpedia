-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.raising_symMap_eq_one_level_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:53:01.755791+00:00
-- url     : https://prove2.me/submissions/922a9f8a-45c2-4429-827b-d73def328605

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_1a.hex_17.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_zero_eq_default
import Theorems.hex_c2.hex_6f.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_succ_eq_sum_contract
import Theorems.hex_cf.hex_ab.Thm_Formalism_CohomologicalDescent_Symmetrization_raising_symMap_succ_eq
import Theorems.hex_bd.hex_09.Thm_Formalism_CohomologicalDescent_Symmetrization_raisingRemainder_eq_first_add_tail
import Theorems.hex_5e.hex_09.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_firstPositionRemainder_eq
import Theorems.hex_e3.hex_dc.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_zero_tailRemainder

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
theorem _root_.solution : ∀ (n : ℕ) (v0 : R × P) (z : Tens R P S.W (n + 1)),
    S.e v0 (S.mu (n + 1) z) = S.mu n (raisingRemainder S n v0 z) := by
  intro n
  induction n with
  | zero =>
    intro v0 z
    rw [raising_symMap_succ_eq, raisingRemainder_eq_first_add_tail, map_add, symMap_firstPositionRemainder_eq, add_comm]
    congr 1
    have h1 : tailRemainder S 0 v0 z = 0 := by simp [tailRemainder]
    rw [h1, map_zero]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [symMap_zero_eq_default]
    have h2 := S.kill v0.2 v0.1 _ ((contr k 0 v z) default).2
    unfold HidaSetting.e
    rw [h2, map_zero]
  | succ m ih =>
    intro v0 z
    rw [raising_symMap_succ_eq, raisingRemainder_eq_first_add_tail, map_add, symMap_firstPositionRemainder_eq, add_comm]
    congr 1
    rw [symMap_succ_eq_sum_contract S m 0]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ih, contract_zero_tailRemainder]
end Formalism.CohomologicalDescent.Symmetrization

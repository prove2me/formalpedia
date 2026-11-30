-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.symMap_swap_contraction_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:50:58.252633+00:00
-- url     : https://prove2.me/submissions/5a1aa1ce-83dc-4008-9e98-54699c99b5e9

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_c6.hex_e2.Thm_Formalism_CohomologicalDescent_Symmetrization_permSecond_apply_comp
import Theorems.hex_8a.hex_6e.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_apply_insertNth
import Theorems.hex_1b.hex_e6.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_zero_apply_cons
import Theorems.hex_46.hex_8a.Thm_Formalism_CohomologicalDescent_Symmetrization_swap_insertNth_eq_update
import Theorems.hex_c2.hex_6f.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_succ_eq_sum_contract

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
theorem _root_.solution (m : ℕ) (v0 : R × P) (z : Tens R P S.W (m + 2)) (t : Fin (m + 1)) :
    S.mu (m + 1) (flippedLetterTerm S (m + 1) v0 z t) =
      S.mu (m + 1) (contr k t.succ v0 (permY k (Equiv.swap 0 t.succ) z)) := by
  rw [symMap_succ_eq_sum_contract S m t, symMap_succ_eq_sum_contract S m 0]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 2
  funext g
  rw [contract_apply_insertNth, contract_zero_apply_cons, contract_apply_insertNth, permSecond_apply_comp]
  have h := swap_insertNth_eq_update t.succ (0 : Fin (m + 1)) v0 (Fin.cons v g)
  rw [Fin.succ_succAbove_zero] at h
  rw [h]
  simp only [flippedLetterTerm, Fin.insertNth_apply_same, Fin.update_insertNth, Fin.cons_zero,
    Fin.update_cons_zero, Fin.insertNth_succ_cons]
end Formalism.CohomologicalDescent.Symmetrization

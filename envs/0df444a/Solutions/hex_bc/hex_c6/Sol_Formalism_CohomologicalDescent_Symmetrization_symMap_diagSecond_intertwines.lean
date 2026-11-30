-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.symMap_diagSecond_intertwines
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:49:37.388438+00:00
-- url     : https://prove2.me/submissions/805ba564-8552-4fce-8e27-ff7402a9af79

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_5d.hex_21.Thm_Formalism_CohomologicalDescent_Symmetrization_onModule_apply_eval
import Theorems.hex_bd.hex_86.Thm_Formalism_CohomologicalDescent_Symmetrization_diagSecond_lowering_commutator
import Theorems.hex_1a.hex_17.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_zero_eq_default
import Theorems.hex_c2.hex_6f.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_succ_eq_sum_contract
import Theorems.hex_27.hex_60.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_zero_diagSecond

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
theorem _root_.solution : ∀ (n : ℕ) (c d : R) (z : Tens R P S.W n),
    S.E (Sum.inr c) (Sum.inr d) (S.mu n z) = S.mu n (diagY k S.EW c d z) := by
  intro n
  induction n with
  | zero =>
    intro c d z
    rw [symMap_zero_eq_default, symMap_zero_eq_default]
    simp [diagY, onModule_apply_eval, HidaSetting.EW]
  | succ n ih =>
    intro c d z
    rw [symMap_succ_eq_sum_contract S n 0 z, symMap_succ_eq_sum_contract S n 0 (diagY k S.EW c d z), map_sum]
    have hv : ∀ v : R × P, S.f v (S.mu n (contr k 0 v (diagY k S.EW c d z))) =
        S.f v (S.mu n (diagY k S.EW c d (contr k 0 v z))) +
          (if v.1 = c then S.f v (S.mu n (contr k 0 (d, v.2) z)) else 0) := by
      intro v
      rw [contract_zero_diagSecond]
      split_ifs <;> simp
    simp_rw [diagSecond_lowering_commutator, ih, hv, Finset.sum_add_distrib]
    congr 1
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
      Finset.sum_comm (f := fun (x : R) (y : P) => if (x, y).1 = c then _ else _)]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp
end Formalism.CohomologicalDescent.Symmetrization

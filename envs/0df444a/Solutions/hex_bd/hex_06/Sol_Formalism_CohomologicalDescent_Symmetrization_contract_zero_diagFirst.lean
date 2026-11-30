-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.contract_zero_diagFirst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:37:05.467733+00:00
-- url     : https://prove2.me/submissions/4d05c2ee-7180-48d2-8100-520281381eb3

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_1b.hex_e6.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_zero_apply_cons
import Theorems.hex_80.hex_12.Thm_Formalism_CohomologicalDescent_Symmetrization_unitFirst_apply_formula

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
theorem _root_.solution (n : ℕ) (w : k) (α β : P) (v : R × P) (z : Tens R P S.W (n + 1)) :
    contr k 0 v (diagX k w α β z) =
      diagX k w α β (contr k 0 v z) - (if v.2 = β then contr k 0 (v.1, α) z else 0) := by
  funext g
  simp only [contract_zero_apply_cons, diagX, LinearMap.sub_apply, Pi.sub_apply, LinearMap.sum_apply,
    LinearMap.add_apply, Pi.add_apply, Finset.sum_apply, unitFirst_apply_formula, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update]
  have h1 : ((if α = β then w • (1 : Module.End k (Tens R P S.W (n + 1))) else 0) z) (Fin.cons v g) =
      ((if α = β then w • (1 : Module.End k (Tens R P S.W n)) else 0) (contr k 0 v z)) g := by
    split_ifs
    · simp [contract_zero_apply_cons]
    · simp
  rw [h1]
  by_cases hc : v.2 = β
  · simp only [hc, if_true, contract_zero_apply_cons]
    abel
  · simp only [hc, if_false, Pi.zero_apply]
    abel
end Formalism.CohomologicalDescent.Symmetrization

-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.jucysMurphyProduct_contract_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:53:55.961153+00:00
-- url     : https://prove2.me/submissions/73408636-6c5d-4a8b-8acb-1f636f3bac78

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_ca.hex_85.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_last_jucysMurphy_castSucc
import Theorems.hex_c1.hex_da.Thm_Formalism_CohomologicalDescent_Symmetrization_intertwine_list_prod
import Theorems.hex_b7.hex_31.Thm_Formalism_CohomologicalDescent_Symmetrization_jucysMurphyProduct_succ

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
variable [DecidableEq R] [DecidableEq P]
variable [Fintype R]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (EM : R → R → Module.End k M) (t : k) (v : R × P) (z : Tens R P M (n + 1)) :
    AA k EM n t (contr k (Fin.last n) v (t • z - xJM k EM (Fin.last n) z)) =
      contr k (Fin.last n) v (AA k EM (n + 1) t z) := by
  rw [jucysMurphyProduct_succ, Module.End.mul_apply]
  unfold AA
  have key := intertwine_list_prod (contr k (Fin.last n) v : Tens R P M (n + 1) →ₗ[k] Tens R P M n) n
    (fun j : Fin n => t • (1 : Module.End k (Tens R P M (n + 1))) - xJM k EM j.castSucc)
    (fun j : Fin n => t • (1 : Module.End k (Tens R P M n)) - xJM k EM j)
    (by intro j x; simp [contract_last_jucysMurphy_castSucc]) ((t • 1 - xJM k EM (Fin.last n)) z)
  rw [key]
  simp
end Formalism.CohomologicalDescent.Symmetrization

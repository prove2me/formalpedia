-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.contract_zero_permSecond_swap_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:37:10.017578+00:00
-- url     : https://prove2.me/submissions/c253a5fd-ad7b-49fe-aba1-37488ec1a238

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_c6.hex_e2.Thm_Formalism_CohomologicalDescent_Symmetrization_permSecond_apply_comp
import Theorems.hex_1b.hex_e6.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_zero_apply_cons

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
theorem _root_.solution (m : ℕ) (j l : Fin m) (v : R × P) (z : Tens R P S.W (m + 1)) :
    contr k 0 v (permY k (Equiv.swap j.succ l.succ) z) = permY k (Equiv.swap j l) (contr k 0 v z) := by
  funext g
  rw [contract_zero_apply_cons, permSecond_apply_comp, permSecond_apply_comp, contract_zero_apply_cons]
  congr 1
  funext s
  refine Fin.cases ?_ (fun t => ?_) s
  · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j).symm (Fin.succ_ne_zero l).symm]
    simp
  · rw [(Fin.succ_injective m).swap_apply]
    simp
end Formalism.CohomologicalDescent.Symmetrization

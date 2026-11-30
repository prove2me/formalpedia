-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.contract_zero_swap_succ_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:34:30.707556+00:00
-- url     : https://prove2.me/submissions/19f49248-b91c-4d90-be68-01d65e531400

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_c6.hex_e2.Thm_Formalism_CohomologicalDescent_Symmetrization_permSecond_apply_comp
import Theorems.hex_8a.hex_6e.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_apply_insertNth
import Theorems.hex_46.hex_8a.Thm_Formalism_CohomologicalDescent_Symmetrization_swap_insertNth_eq_update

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
theorem _root_.solution (n : ℕ) (v0 : R × P) (z : Tens R P S.W (n + 1)) (t : Fin n) (g : Fin n → R × P) :
    contr k 0 v0 (permY k (Equiv.swap 0 t.succ) z) g =
      z (Fin.cons ((g t).1, v0.2) (Function.update g t (v0.1, (g t).2))) := by
  rw [contract_apply_insertNth, permSecond_apply_comp, Equiv.swap_comm]
  have h := swap_insertNth_eq_update (0 : Fin (n + 1)) t v0 g
  rw [Fin.zero_succAbove] at h
  rw [h, Fin.insertNth_zero']
end Formalism.CohomologicalDescent.Symmetrization

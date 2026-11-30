-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LP.lpc_unitY_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:37:04.724147+00:00
-- url     : https://prove2.me/submissions/b9d7cc62-cc4e-4c40-92d3-0da48ce409f2

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_a1.hex_6b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LpcDpartCommEps
import Theorems.hex_c4.hex_e0.Thm_Formalism_CohomologicalDescent_Symmetrization_unitOnTensor_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
variable (K : Type*) {R P M : Type*} [CommRing K] [AddCommGroup M] [Module K M] [DecidableEq R] [DecidableEq P] {n : ℕ}
namespace Formalism.CohomologicalDescent.LP
theorem _root_.solution (s : Fin n) (a : R) (z : Tens R P M n) (g : Fin n → R × P) :
    unitY K s a a z g = if (g s).1 = a then z g else 0 := by
  rw [unitOnTensor_apply]
  split_ifs with h
  · congr 1
    rw [← h]
    exact Function.update_eq_self _ _
  · rfl
end Formalism.CohomologicalDescent.LP

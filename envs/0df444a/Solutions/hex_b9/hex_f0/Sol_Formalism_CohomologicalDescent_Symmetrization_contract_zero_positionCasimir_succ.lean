-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.contract_zero_positionCasimir_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:37:10.962783+00:00
-- url     : https://prove2.me/submissions/f5ac9bbc-af94-4030-9471-6362c3bb1bcb

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_1b.hex_e6.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_zero_apply_cons
import Theorems.hex_92.hex_c3.Thm_Formalism_CohomologicalDescent_Symmetrization_mixedCasimir_apply_sum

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
theorem _root_.solution (m : ℕ) (j : Fin m) (v : R × P) (z : Tens R P S.W (m + 1)) :
    contr k 0 v (Om k S.EW j.succ z) = Om k S.EW j (contr k 0 v z) := by
  funext g
  simp only [contract_zero_apply_cons, mixedCasimir_apply_sum, Fin.cons_succ, ← Fin.cons_update]
end Formalism.CohomologicalDescent.Symmetrization

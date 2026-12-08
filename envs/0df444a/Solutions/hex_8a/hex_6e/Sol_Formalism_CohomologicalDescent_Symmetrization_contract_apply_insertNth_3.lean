-- Prove2me | solution 3 for Formalism.CohomologicalDescent.Symmetrization.contract_apply_insertNth
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:12:07.035125+00:00
-- url     : https://prove2.me/submissions/7fbcda77-589e-4e9f-abea-4541e5d97e33

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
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
variable (k : Type*) {R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
theorem solution (j : Fin (n + 1)) (v : R × P) (z : Tens R P M (n + 1)) (g : Fin n → R × P) :
    contr k j v z g = z (j.insertNth v g) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold contr; try unfold j.insertNth; first | rfl | omega | ring | norm_num | simp_all | grind)

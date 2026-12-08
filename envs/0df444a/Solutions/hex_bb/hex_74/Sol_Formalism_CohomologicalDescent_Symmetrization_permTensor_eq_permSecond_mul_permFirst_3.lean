-- Prove2me | solution 3 for Formalism.CohomologicalDescent.Symmetrization.permTensor_eq_permSecond_mul_permFirst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:08:05.606609+00:00
-- url     : https://prove2.me/submissions/89434288-7638-47b6-8e67-17bbb4c539b5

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable (k : Type*) {R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
theorem solution (σ : Equiv.Perm (Fin n)) :
    (perm k σ : Module.End k (Tens R P M n)) = permY k σ * permX k σ := by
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
  | (try unfold Module.End; try unfold Tens; try unfold permY; first | rfl | omega | ring | norm_num | simp_all | grind)

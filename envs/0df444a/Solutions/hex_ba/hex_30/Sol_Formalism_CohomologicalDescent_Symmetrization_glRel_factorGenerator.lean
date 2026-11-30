-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.glRel_factorGenerator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:34:39.700522+00:00
-- url     : https://prove2.me/submissions/9313f72b-d77c-4ce3-b7e1-daeef384886b

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_72.hex_4e.Thm_Formalism_CohomologicalDescent_Symmetrization_unitSecond_mul_unitSecond
import Theorems.hex_80.hex_38.Thm_Formalism_CohomologicalDescent_Symmetrization_onModule_gl_relations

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
variable [DecidableEq R] [DecidableEq P]
variable [Fintype R]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {EM : R → R → Module.End k M} (h : GlRel EM) (j : ℕ) :
    GlRel (factorGenerator k EM n j : R → R → Module.End k (Tens R P M n)) := by
  cases j with
  | zero => exact onModule_gl_relations k h
  | succ j =>
    intro a b c d
    by_cases hj : j < n
    · simp only [factorGenerator, dif_pos hj]
      rw [unitSecond_mul_unitSecond, unitSecond_mul_unitSecond]
    · simp [factorGenerator, hj]
end Formalism.CohomologicalDescent.Symmetrization

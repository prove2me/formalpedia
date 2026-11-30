-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.permSecond_mul_unitSecond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:34:47.903074+00:00
-- url     : https://prove2.me/submissions/e62cbc68-f7ee-4c25-9c22-fdd6bab16212

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_95.hex_c3.Thm_Formalism_CohomologicalDescent_Symmetrization_permSecond_apply
import Theorems.hex_6d.hex_df.Thm_Formalism_CohomologicalDescent_Symmetrization_update_first_snd_eq
import Theorems.hex_c4.hex_e0.Thm_Formalism_CohomologicalDescent_Symmetrization_unitOnTensor_apply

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
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (σ : Equiv.Perm (Fin n)) (i : Fin n) (a b : R) :
    (permY k σ * unitY k i a b : Module.End k (Tens R P M n)) = unitY k (σ i) a b * permY k σ := by
  refine LinearMap.ext fun z => funext fun g => ?_
  simp only [Module.End.mul_apply, unitOnTensor_apply, permSecond_apply]
  split_ifs with h
  · congr 1
    funext s
    refine Prod.ext ?_ ?_
    · by_cases hs : s = i
      · subst hs; simp
      · have h2 : σ s ≠ σ i := fun e => hs (σ.injective e)
        simp [Function.update_of_ne hs, Function.update_of_ne h2]
    · exact (update_first_snd_eq (fun s => ((g (σ s)).1, (g s).2)) i b s).trans
        (update_first_snd_eq g (σ i) b s).symm
  · rfl
end Formalism.CohomologicalDescent.Symmetrization

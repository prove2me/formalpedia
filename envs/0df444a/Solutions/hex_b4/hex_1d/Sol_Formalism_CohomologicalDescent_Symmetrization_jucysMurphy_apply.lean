-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.jucysMurphy_apply
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:45:33.646+00:00
-- url     : https://prove2.me/submissions/25c12282-493e-481e-940e-759ff40d4d74

import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
end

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
theorem _root_.solution (EM : R → R → Module.End k M) (j : Fin n) (z : Tens R P M n) (g) :
    xJM k EM j z g = ∑ b', EM b' (g j).1 (z (Function.update g j (b', (g j).2))) +
      ∑ j' ∈ Finset.univ.filter (· < j), z (fun s => ((g (Equiv.swap j' j s)).1, (g s).2))  := by
  have hom : Om k EM j z g = ∑ b', EM b' (g j).1 (z (Function.update g j (b', (g j).2))) := by
    unfold Formalism.CohomologicalDescent.Symmetrization.Om
    rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single (g j).1]
    · rw [LinearMap.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl (fun b' _ => ?_)
      show (if (g j).1 = (g j).1 then LinearMap.proj (Function.update g j (b', (g j).2)) else 0 : _ →ₗ[k] M)
        (Formalism.CohomologicalDescent.Symmetrization.onM k (EM b' (g j).1) z) = _
      rw [if_pos rfl]
      rfl
    · intro b _ hb
      rw [LinearMap.sum_apply, Finset.sum_apply]
      refine Finset.sum_eq_zero (fun b' _ => ?_)
      show (if (g j).1 = b then LinearMap.proj (Function.update g j (b', (g j).2)) else 0 : _ →ₗ[k] M)
        (Formalism.CohomologicalDescent.Symmetrization.onM k (EM b' b) z) = _
      rw [if_neg (Ne.symm hb)]
      rfl
    · exact fun h => absurd (Finset.mem_univ _) h
  unfold Formalism.CohomologicalDescent.Symmetrization.xJM
  rw [LinearMap.add_apply, Pi.add_apply, hom, LinearMap.sum_apply, Finset.sum_apply]
  rfl


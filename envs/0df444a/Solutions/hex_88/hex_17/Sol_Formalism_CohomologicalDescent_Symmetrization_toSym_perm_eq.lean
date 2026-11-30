-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.toSym_perm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:37:21.155521+00:00
-- url     : https://prove2.me/submissions/cc67a48c-a87d-4a2d-a141-d60b33d33baa

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_8a.hex_26.Thm_Formalism_CohomologicalDescent_Symmetrization_permOnTensor_apply
import Theorems.hex_32.hex_43.Thm_Formalism_CohomologicalDescent_Symmetrization_content_comp_perm_eq
import Theorems.hex_da.hex_82.Thm_Formalism_CohomologicalDescent_Symmetrization_toSym_apply_sum_fiber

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
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] [DecidableEq R] [DecidableEq P] [Fintype R]
  [Fintype P] {n : ℕ}
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (z : Tens R P M n) (σ : Equiv.Perm (Fin n)) : toSym k (perm k σ z) = toSym k z := by
  funext m
  rw [toSym_apply_sum_fiber, toSym_apply_sum_fiber]
  simp only [permOnTensor_apply]
  refine Finset.sum_bij (fun g _ => g ∘ σ) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [content_comp_perm_eq, hg]
  · intro a _ b _ hab
    funext s
    have := congrFun hab (σ⁻¹ s)
    simpa using this
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    refine ⟨g ∘ (σ⁻¹ : Equiv.Perm (Fin n)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [content_comp_perm_eq, hg]
    · funext s; simp
  · intro g _; rfl
end Formalism.CohomologicalDescent.Symmetrization

-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.symMap_perm_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:12:59.963613+00:00
-- url     : https://prove2.me/submissions/f1d1411b-0917-4c50-8431-61e327867211

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_a9.hex_ed.Thm_Formalism_CohomologicalDescent_Symmetrization_perm_tensor_apply
import Theorems.hex_53.hex_bc.Thm_Formalism_CohomologicalDescent_Symmetrization_wordProduct_comp_perm
import Theorems.hex_ad.hex_15.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_apply_sum_words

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
  (S : HidaSetting k V P R)
variable [Fintype P] [Fintype R]
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (n : ℕ) (σ : Equiv.Perm (Fin n)) (z : Tens R P S.W n) :
    S.mu n (perm k σ z) = S.mu n z := by
  simp only [symMap_apply_sum_words, perm_tensor_apply]
  rw [← (Equiv.arrowCongr σ (Equiv.refl (R × P))).sum_comp]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h : (Equiv.arrowCongr σ (Equiv.refl (R × P))) g = g ∘ σ.symm := rfl
  have h2 : (g ∘ σ.symm) ∘ σ = g := by
    funext s
    simp
  rw [h, wordProduct_comp_perm, h2]
end Formalism.CohomologicalDescent.Symmetrization

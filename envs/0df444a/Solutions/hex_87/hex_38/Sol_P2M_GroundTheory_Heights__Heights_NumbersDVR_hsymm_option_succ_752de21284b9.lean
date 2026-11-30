-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_hsymm_option_succ_752de21284b9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:04:57.367711+00:00
-- url     : https://prove2.me/submissions/6078e42c-5e3a-4baf-9740-041347407a48

import Mathlib
import Definitions.hex_09.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagClosure
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_a8.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreClosureNumber

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution (α : Type*) [Fintype α] [DecidableEq α] (c : ℕ) :
    hsymm (Option α) ℤ (c + 1) =
      X none * hsymm (Option α) ℤ c + rename some (hsymm α ℤ (c + 1)) := by
  have hL : hsymm (Option α) ℤ (c + 1) = ∑ u : Sym (Option α) c ⊕ Sym α (c + 1),
      (((symOptionSuccEquiv (α := α) (n := c)).symm u).1.map X).prod :=
    (Equiv.sum_comp (symOptionSuccEquiv (α := α) (n := c)).symm
      (fun s : Sym (Option α) (c + 1) => (s.1.map X).prod)).symm
  rw [hL, Fintype.sum_sum_type]
  unfold hsymm
  rw [Finset.mul_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    show ((none ::ₘ s.1).map X).prod = _
    rw [Multiset.map_cons, Multiset.prod_cons]
  · refine Finset.sum_congr rfl fun s _ => ?_
    show ((s.1.map Function.Embedding.some).map X).prod = _
    simp only [map_multiset_prod, Multiset.map_map, Function.comp_def, rename_X,
      Function.Embedding.some_apply]
end GroundTheory.Heights₂.Heights.NumbersDVR

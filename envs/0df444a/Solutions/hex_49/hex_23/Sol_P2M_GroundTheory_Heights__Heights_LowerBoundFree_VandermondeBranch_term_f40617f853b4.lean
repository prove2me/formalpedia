-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandermondeBranch_term_f40617f853b4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:07:34.03606+00:00
-- url     : https://prove2.me/submissions/68056f1d-4612-4cc5-9107-66a0d0d11bc5

import Mathlib
import Definitions.hex_94.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVandermondeBranch
import Definitions.hex_01.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVandermondeBranch
import Theorems.hex_29.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VandermondeBranch_mul_eval_sub_one_b9203af23427

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open Polynomial Finset Equiv
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace VandermondeBranch
theorem _root_.solution {j : ℕ} (v : Fin j → ℚ) (σ : Perm (Fin j)) (i₀ : Fin j) :
    v (σ i₀) * ∏ i : Fin j, (descPochhammer ℚ (i : ℕ)).eval
        (Function.update v (σ i₀) (v (σ i₀) - 1) (σ i)) =
      (∏ i : Fin j, (descPochhammer ℚ (i : ℕ)).eval (v (σ i))) * (v (σ i₀) - (i₀ : ℕ)) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ i₀), ← Finset.mul_prod_erase univ _ (mem_univ i₀)]
  have hrest : ∏ i ∈ univ.erase i₀, (descPochhammer ℚ (i : ℕ)).eval
        (Function.update v (σ i₀) (v (σ i₀) - 1) (σ i)) =
      ∏ i ∈ univ.erase i₀, (descPochhammer ℚ (i : ℕ)).eval (v (σ i)) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : σ i ≠ σ i₀ := fun h => (Finset.ne_of_mem_erase hi) (σ.injective h)
    rw [Function.update_of_ne hne]
  rw [hrest, Function.update_self, ← mul_assoc, VandermondeBranch.mul_eval_sub_one]
  ring
end VandermondeBranch
end GroundTheory.Heights₂.Heights.LowerBoundFree

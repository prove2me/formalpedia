-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.RankDecomp.U0_le_kerM_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:36:51.292633+00:00
-- url     : https://prove2.me/submissions/311e9072-4479-4723-bd91-7f5a0165b886

import Mathlib
import Definitions.hex_93.hex_4b.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_SingleMemInitialCoordSubspace
import Definitions.hex_b6.hex_62.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldRank
import Theorems.hex_fe.hex_e4.Thm_GroundTheory_Automorphic_GJGlobal_RankDecomp_mem_kerM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Function Module
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
open GroundTheory.Automorphic.GJGlobal.RankDecomp
variable {K : Type*} [Field K] {n : ℕ} (k : ℕ)
variable {k}
namespace GroundTheory.Automorphic.GJGlobal.RankDecomp
theorem _root_.solution {Z : Matrix (Fin n) (Fin n) K} :
    U0 k ≤ kerM Z ↔ ∀ i j : Fin n, (j : ℕ) < k → Z i j = 0 := by
  classical
  constructor
  · intro h i j hj
    have := h (single_mem_U0 hj 1)
    rw [mem_kerM, Matrix.mulVec_single_one] at this
    exact congrFun this i
  · intro h v hv
    rw [mem_kerM]
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : (j : ℕ) < k
    · rw [h i j hj, zero_mul]
    · rw [hv j (not_lt.1 hj), mul_zero]
end GroundTheory.Automorphic.GJGlobal.RankDecomp

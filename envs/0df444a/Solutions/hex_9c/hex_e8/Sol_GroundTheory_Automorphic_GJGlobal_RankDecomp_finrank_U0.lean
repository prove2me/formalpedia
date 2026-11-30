-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.RankDecomp.finrank_U0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:38:01.449262+00:00
-- url     : https://prove2.me/submissions/12ec1019-8925-4509-87a2-1715180185ad

import Mathlib
import Definitions.hex_93.hex_4b.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_SingleMemInitialCoordSubspace
import Definitions.hex_b6.hex_62.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldRank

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
theorem _root_.solution (hk : k ≤ n) : finrank K (U0 (K := K) (n := n) k) = k := by
  classical
  let f : (Fin k → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun w i => if h : (i : ℕ) < k then w ⟨i, h⟩ else 0
      map_add' := fun a b => by funext i; by_cases h : (i : ℕ) < k <;> simp [h]
      map_smul' := fun c a => by funext i; by_cases h : (i : ℕ) < k <;> simp [h] }
  have hinj : Injective f := by
    intro a b hab
    funext j
    have := congrFun hab ⟨j, lt_of_lt_of_le j.2 hk⟩
    simpa [f, j.2] using this
  have hrange : LinearMap.range f = U0 k := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩ i hi
      simp [f, not_lt.2 hi]
    · intro hv
      refine ⟨fun j => v ⟨j, lt_of_lt_of_le j.2 hk⟩, funext fun i => ?_⟩
      by_cases h : (i : ℕ) < k
      · simp [f, h]
      · simp [f, h, hv i (not_lt.1 h)]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, finrank_fin_fun]
end GroundTheory.Automorphic.GJGlobal.RankDecomp

-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.RankDecomp.mulVec_mem_U0_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:37:03.715481+00:00
-- url     : https://prove2.me/submissions/d556f20a-639f-403c-b3cc-bd71be34f5f0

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
theorem _root_.solution {p : GL (Fin n) K} (hp : p ∈ parabolic k) (v : Fin n → K) :
    (p : Matrix (Fin n) (Fin n) K).mulVec v ∈ U0 k ↔ v ∈ U0 k := by
  constructor
  · intro h
    have := (isBlockUpper_iff.1 hp.2) _ h
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec] at this
  · exact fun h => isBlockUpper_iff.1 hp.1 v h
end GroundTheory.Automorphic.GJGlobal.RankDecomp

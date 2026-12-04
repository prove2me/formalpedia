-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.UnfoldGL.thetaR_ratOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:50:47.973529+00:00
-- url     : https://prove2.me/submissions/c783f499-2ff9-46d7-b5ea-0039e312ed1d

import Mathlib
import Definitions.hex_ef.hex_c2.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldSetup
import Definitions.hex_83.hex_9b.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfold
import Theorems.hex_f6.hex_e5.Thm_GroundTheory_Automorphic_GJGlobal_UnfoldGL_mul_ratMat_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function NumberField Filter Topology
open scoped ENNReal NNReal NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.UnfoldGL
open Reduction AutomorphicForm RightCosetSpace RankDecomp CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal.UnfoldGL
theorem _root_.solution {k : ℕ} (hk : k ≤ n) (Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ)
    (y : AdelicGLn.AdelicGL K n) {p : GL (Fin n) K} (hp : p ∈ parabolic (K := K) (n := n) k)
    (g : normOneGL K n) : thetaR k Φ y (ratOne K n p * g) = thetaR k Φ y g := by
  rw [thetaR, thetaR, ← (rightMulR hk hp).tsum_eq (fun Z : R (K := K) (n := n) k =>
    Φ ((y : Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat (Z : Matrix (Fin n) (Fin n) K) *
      ((g : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K])))]
  refine tsum_congr fun Z => ?_
  show _ = Φ ((y : Matrix (Fin n) (Fin n) 𝔸[K]) *
    ratMat ((Z : Matrix (Fin n) (Fin n) K) * (p : Matrix (Fin n) (Fin n) K)) *
      ((g : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]))
  rw [mul_ratMat_mul]
end GroundTheory.Automorphic.GJGlobal.UnfoldGL

-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.uni_pd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:49:07.670038+00:00
-- url     : https://prove2.me/submissions/347130e1-86f8-42c8-983d-7ce79c79c752

import Mathlib
import Definitions.hex_10.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_MzMulEqOne
import Theorems.hex_b0.hex_f3.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_mz_mul_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Module
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
theorem _root_.solution (U V : Matrix ι ι ℤ) (hVU : V * U = 1) (G : Matrix ι ι ℝ) (hG : G.PosDef) :
    ((mz U)ᵀ * G * mz U).PosDef := by
  have hVUr := mz_mul_eq_one hVU
  have hinj : Function.Injective (mz U).mulVec := by
    intro x y hxy
    have h1 : mz V *ᵥ (mz U *ᵥ x) = mz V *ᵥ (mz U *ᵥ y) := by rw [hxy]
    rwa [mulVec_mulVec, mulVec_mulVec, hVUr, one_mulVec, one_mulVec] at h1
  have := hG.conjTranspose_mul_mul_same hinj
  rwa [conjTranspose_eq_transpose_of_trivial] at this
end PositivityTheory.KB.SmoothPartitionUnityBasic.TZ

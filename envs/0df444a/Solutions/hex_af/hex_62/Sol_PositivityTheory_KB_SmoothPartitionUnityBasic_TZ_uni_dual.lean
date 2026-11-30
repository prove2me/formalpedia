-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.uni_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:49:04.404132+00:00
-- url     : https://prove2.me/submissions/e4c62283-8970-42e4-80c1-24629df87be5

import Mathlib
import Definitions.hex_10.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_MzMulEqOne
import Theorems.hex_c9.hex_cd.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_mz_apply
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
theorem _root_.solution (U V : Matrix ι ι ℤ) (hUV : U * V = 1) (hVU : V * U = 1) (G : Matrix ι ι ℝ)
    (hG : G.PosDef) (δ : ℝ) (hD : Dual G δ) : Dual ((mz U)ᵀ * G * mz U) δ := by
  have hUVr := mz_mul_eq_one hUV
  have hVUr := mz_mul_eq_one hVU
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  have hinv : ((mz U)ᵀ * G * mz U)⁻¹ = mz V * G⁻¹ * (mz V)ᵀ := by
    apply Matrix.inv_eq_left_inv
    have hT : (mz V)ᵀ * (mz U)ᵀ = 1 := by rw [← transpose_mul, hUVr, transpose_one]
    calc mz V * G⁻¹ * (mz V)ᵀ * ((mz U)ᵀ * G * mz U)
        = mz V * (G⁻¹ * (((mz V)ᵀ * (mz U)ᵀ) * G)) * mz U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hT, Matrix.one_mul, nonsing_inv_mul G hu, Matrix.mul_one, hVUr]
  intro c hc
  rw [hinv, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (cz c) (mz V), ← mulVec_transpose]
  have e : (mz V)ᵀ *ᵥ cz c = cz (Vᵀ *ᵥ c) := by
    funext i
    simp [cz, mz_apply, mulVec, dotProduct, transpose_apply]
  rw [e]
  apply hD
  intro h0
  apply hc
  have h1 : Uᵀ *ᵥ (Vᵀ *ᵥ c) = Uᵀ *ᵥ 0 := by rw [h0]
  rwa [mulVec_mulVec, ← transpose_mul, hVU, transpose_one, one_mulVec, mulVec_zero] at h1
end PositivityTheory.KB.SmoothPartitionUnityBasic.TZ

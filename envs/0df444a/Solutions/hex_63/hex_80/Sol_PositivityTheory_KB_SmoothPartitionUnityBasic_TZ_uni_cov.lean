-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.uni_cov
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:08:08.75+00:00
-- url     : https://prove2.me/submissions/57b5eb81-98cf-4c88-8456-fd853bdbd813

import Mathlib
import Definitions.hex_10.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_MzMulEqOne
import Theorems.hex_7c.hex_ea.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_cz_mulVec
import Theorems.hex_b0.hex_f3.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_mz_mul_eq_one
import Theorems.hex_61.hex_eb.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_quad_mz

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
theorem _root_.solution (U V : Matrix ι ι ℤ) (hUV : U * V = 1) (G : Matrix ι ι ℝ) (R : ℝ)
    (hC : Cov ((mz U)ᵀ * G * mz U) R) : Cov G R := by
  have hUVr := mz_mul_eq_one hUV
  intro p
  obtain ⟨c, hc⟩ := hC (mz V *ᵥ p)
  refine ⟨U *ᵥ c, ?_⟩
  have e : p - cz (U *ᵥ c) = mz U *ᵥ (mz V *ᵥ p - cz c) := by
    rw [mulVec_sub, mulVec_mulVec, hUVr, one_mulVec, cz_mulVec]
  rw [e, quad_mz]
  exact hc
end PositivityTheory.KB.SmoothPartitionUnityBasic.TZ

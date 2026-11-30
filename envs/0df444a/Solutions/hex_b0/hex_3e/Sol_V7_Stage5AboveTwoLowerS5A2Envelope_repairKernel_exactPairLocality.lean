-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.repairKernel_exactPairLocality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:32:50.210112+00:00
-- url     : https://prove2.me/submissions/245d3f36-cc4c-4651-8eb8-99149cf12328

import Definitions.hex_da.hex_54.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelAssembly
import Definitions.hex_c5.hex_e7.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalLocalityClosure
import Definitions.hex_0c.hex_9f.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Closure
import Theorems.hex_92.hex_31.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairKernel_value_realization
import Theorems.hex_3d.hex_f5.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairKernel_coordinateGradient
import Theorems.hex_50.hex_93.Thm_V7_Stage5AboveTwoLowerResume_exactPairLocality_lowerKernelPhi
import Theorems.hex_57.hex_d1.Thm_V7_Stage5AboveTwoLower_S5ARepair_one_lt_repairTheta
import Theorems.hex_a7.hex_a4.Thm_V7_Stage5AboveTwoLower_S5ARepair_repairTheta_lt_101_div_100
import Theorems.hex_75.hex_83.Thm_V7_Stage5AboveTwoLower_S5ARepair_two_mul_repairTheta_lt_kernelR0
import Theorems.hex_8f.hex_57.Thm_V7_Stage5AboveTwoLower_two_lt_kernelR0


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    ∀ (chi : ℝ), 0 < chi → ∀ ell₁ ell₂ : Point d → ℝ,
      O3.IsConvexObjective ell₁ → IsOneLipschitz p ell₁ →
      O3.IsConvexObjective ell₂ → IsOneLipschitz p ell₂ →
      ∀ x, (∀ v, lpNorm p v ≤ chi → ell₁ (x + v) = ell₂ (x + v)) →
        ((repairKernel p d).smooth chi ell₁).observe x =
          ((repairKernel p d).smooth chi ell₂).observe x := by
  exact exactPairLocality_lowerKernelPhi (repairKernel p d)
    (two_lt_kernelR0 hp hd) (min_le_left _ _)
    (one_lt_repairTheta hp hd)
    ((repairTheta_lt_101_div_100 hp hd).trans (by norm_num))
    (two_mul_repairTheta_lt_kernelR0 hp hd) rfl
    repairKernel_value_realization (repairKernel_coordinateGradient hp hd)
end V7.Stage5AboveTwoLowerS5A2Envelope

-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.s5a2_envelope_derivative_smoothness_closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:14:37.395168+00:00
-- url     : https://prove2.me/submissions/37f5a6e9-8695-4182-b2b3-09389f0d9dba

import Definitions.hex_da.hex_54.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelAssembly
import Definitions.hex_c5.hex_e7.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalLocalityClosure
import Definitions.hex_0c.hex_9f.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Closure
import Theorems.hex_92.hex_31.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairKernel_value_realization
import Theorems.hex_3d.hex_f5.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairKernel_coordinateGradient
import Theorems.hex_57.hex_f4.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairKernel_smooth
import Theorems.hex_b0.hex_3e.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_repairKernel_exactPairLocality

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    (∀ (chi : ℝ), 0 < chi → ∀ (ell : Point d → ℝ),
      O3.IsConvexObjective ell → IsOneLipschitz p ell → ∀ x,
      ((repairKernel p d).smooth chi ell).value x =
        localSmoothingValue (repairKernel p d) chi ell x) ∧
    SmoothingCoordinateGradientCore (repairKernel p d) ∧
    (∀ (chi : ℝ), 0 < chi → ∀ ell : Point d → ℝ,
      O3.IsConvexObjective ell → IsOneLipschitz p ell →
      IsLpSmooth p ((repairKernel p d).Mpd / chi)
        ((repairKernel p d).smooth chi ell)) ∧
    (∀ (chi : ℝ), 0 < chi → ∀ ell₁ ell₂ : Point d → ℝ,
      O3.IsConvexObjective ell₁ → IsOneLipschitz p ell₁ →
      O3.IsConvexObjective ell₂ → IsOneLipschitz p ell₂ →
      ∀ x, (∀ v, lpNorm p v ≤ chi → ell₁ (x + v) = ell₂ (x + v)) →
        ((repairKernel p d).smooth chi ell₁).observe x =
          ((repairKernel p d).smooth chi ell₂).observe x) := by
  exact ⟨repairKernel_value_realization,
    repairKernel_coordinateGradient hp hd,
    repairKernel_smooth hp hd,
    repairKernel_exactPairLocality hp hd⟩
end V7.Stage5AboveTwoLowerS5A2Envelope

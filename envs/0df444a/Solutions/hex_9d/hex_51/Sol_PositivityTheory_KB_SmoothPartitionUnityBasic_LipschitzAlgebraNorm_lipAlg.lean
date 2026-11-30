-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm.lipAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:07.564744+00:00
-- url     : https://prove2.me/submissions/b2fecfb8-8671-4be9-b0b1-7e7b0a0af76a

import Mathlib
import Definitions.hex_cd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Hadam
import Definitions.hex_0a.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_DiagForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm
theorem _root_.solution (δ Ah Ak H K : ℝ) (hδ : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4) (hAh : 0 < Ah) (h1 : (1 - δ) * Ah ≤ Ak)
    (h2 : Ak ≤ (1 + δ) * Ah) (hH : 0 ≤ H) (hK : |K - H| ≤ δ * H) :
    |Ak⁻¹ * K - Ah⁻¹ * H| ≤ 3 * δ * (Ah⁻¹ * H) := by
  have hAk : 0 < Ak := by nlinarith
  have e : Ak⁻¹ * K - Ah⁻¹ * H = (Ah * (K - H) + H * (Ah - Ak)) / (Ak * Ah) := by
    field_simp
    ring
  have e2 : 3 * δ * (Ah⁻¹ * H) = 3 * δ * H * Ak / (Ak * Ah) := by
    field_simp
  rw [e, e2, abs_div, abs_of_pos (mul_pos hAk hAh)]
  apply div_le_div_of_nonneg_right _ (mul_pos hAk hAh).le
  have hd : |Ah - Ak| ≤ δ * Ah := by
    rw [abs_le]
    constructor <;> nlinarith
  have h3 : 0 ≤ 3 * Ak - 2 * Ah := by nlinarith
  calc |Ah * (K - H) + H * (Ah - Ak)| ≤ |Ah * (K - H)| + |H * (Ah - Ak)| := abs_add_le _ _
    _ = Ah * |K - H| + H * |Ah - Ak| := by rw [abs_mul, abs_mul, abs_of_pos hAh, abs_of_nonneg hH]
    _ ≤ Ah * (δ * H) + H * (δ * Ah) := by gcongr
    _ ≤ 3 * δ * H * Ak := by nlinarith [mul_nonneg (mul_nonneg hδ hH) h3]
end PositivityTheory.KB.SmoothPartitionUnityBasic.LipschitzAlgebraNorm

-- Prove2me | solution 1 for GlobalTheory.EX.factor_products_le_rpow_three_hundred_seventy_seven
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:42:06.465319+00:00
-- url     : https://prove2.me/submissions/6f4e8e27-faf4-4e8a-8073-ab28655d5bff

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_d4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScaleStatement
import Definitions.hex_fd.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowTOLower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX
namespace GlobalTheory.EX
theorem _root_.solution (x c W Dy k f m d : ℝ) (hx : 1 ≤ x) (hc0 : 0 ≤ c) (hc : c ^ 4 ≤ x)
    (hW0 : 0 ≤ W) (hW : W ^ 4 ≤ x ^ 330) (hD0 : 0 ≤ Dy) (hD : Dy ≤ x ^ 12)
    (hk0 : 0 ≤ k) (hk : k ≤ x ^ 5) (hf0 : 0 ≤ f) (hm : 1 ≤ m) (hkf : k * f / m ≤ x ^ 7)
    (hd : 1 / x ≤ d) :
    (c * W) ^ 4 * Dy ^ 3 * k * f * x / (m * d) ≤ x ^ 377 ∧ Dy * k / m ≤ x ^ 377 := by
  have hx0 : 0 < x := by linarith
  have hm0 : 0 < m := by linarith
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hd' : 1 / d ≤ x := by
    rw [div_le_iff₀ hd0]
    rw [div_le_iff₀ hx0] at hd
    linarith
  refine ⟨?_, ?_⟩
  · calc (c * W) ^ 4 * Dy ^ 3 * k * f * x / (m * d)
        = c ^ 4 * W ^ 4 * Dy ^ 3 * (k * f / m) * x * (1 / d) := by field_simp
      _ ≤ x * x ^ 330 * (x ^ 12) ^ 3 * x ^ 7 * x * x := by gcongr
      _ = x ^ 376 := by ring
      _ ≤ x ^ 377 := pow_le_pow_right₀ hx (by norm_num)
  · calc Dy * k / m ≤ Dy * k := div_le_self (by positivity) hm
      _ ≤ x ^ 12 * x ^ 5 := by gcongr
      _ = x ^ 17 := by ring
      _ ≤ x ^ 377 := pow_le_pow_right₀ hx (by norm_num)
end GlobalTheory.EX

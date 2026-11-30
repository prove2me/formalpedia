-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.Nu.fourth_bound_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:22:45.802523+00:00
-- url     : https://prove2.me/submissions/a2c3efe1-c4dc-4682-8202-6dddcc7588ad

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5 Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
namespace Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
theorem _root_.solution (z C lx La a k p0 x : ℝ) (hC : 0 ≤ C) (hlx : 0 ≤ lx) (hLa : 0 ≤ La) (ha : 0 ≤ a)
    (hx : 0 < x) (hk : 0 < k) (hl : z * (1 + z) ≤ 2 * x) (hg : 4 * C * lx ≤ x) (h1 : La * x ^ 3 ≤ k) (h2 : x ^ 3 ≤ p0) :
    z * (1 + z) * (C * lx * (La * a / k + a / p0)) ≤ a / x := by
  have hx3 : 0 < x ^ 3 := pow_pos hx 3
  have hp0 : 0 < p0 := lt_of_lt_of_le hx3 h2
  have hbr0 : 0 ≤ La * a / k + a / p0 :=
    add_nonneg (div_nonneg (mul_nonneg hLa ha) hk.le) (div_nonneg ha hp0.le)
  have hQ0 : 0 ≤ C * lx * (La * a / k + a / p0) := mul_nonneg (mul_nonneg hC hlx) hbr0
  have b1 : La * a / k ≤ a / x ^ 3 := by
    rw [div_le_div_iff₀ hk hx3]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha]
  have b2 : a / p0 ≤ a / x ^ 3 := div_le_div_of_nonneg_left ha hx3 h2
  have hax : 0 ≤ a / x ^ 3 := div_nonneg ha hx3.le
  have b3 : C * lx * (La * a / k + a / p0) ≤ x / 4 * (2 * (a / x ^ 3)) :=
    mul_le_mul (by linarith) (by linarith) hbr0 (by positivity)
  calc z * (1 + z) * (C * lx * (La * a / k + a / p0))
      ≤ 2 * x * (C * lx * (La * a / k + a / p0)) := mul_le_mul_of_nonneg_right hl hQ0
    _ ≤ 2 * x * (x / 4 * (2 * (a / x ^ 3))) := mul_le_mul_of_nonneg_left b3 (by positivity)
    _ = a / x := by
      have hx0 : x ≠ 0 := hx.ne'
      first
        | (field_simp; ring)
        | field_simp
end Formalism.MainNotions.AuxBlock8.Pf.G5.Nu

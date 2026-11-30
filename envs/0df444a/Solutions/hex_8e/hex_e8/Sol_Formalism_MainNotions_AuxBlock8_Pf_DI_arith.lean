-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.DI_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:23:01.469742+00:00
-- url     : https://prove2.me/submissions/4830812b-4f14-41e7-85fb-0138b58063f2

import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum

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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (x DI Np Y2 N1 k lb : ℝ) (hx : 1 ≤ x) (hDI0 : 0 ≤ DI) (hNp0 : 0 ≤ Np) (hN10 : 0 ≤ N1) (hk0 : 0 ≤ k)
    (hlb0 : 0 ≤ lb) (hDI : 320 * DI + 1 ≤ x) (hNp : Np ≤ 40 * x ^ 3) (hY2 : Y2 = x ^ 26) (hN1 : N1 ≤ x) (hk : k ≤ x ^ 6)
    (hlb : lb ≤ 4 * x) : DI * Np * Y2 * (N1 ^ 5 + k ^ 3) * lb + 1 ≤ x ^ 49 := by
  have hx0 : 0 ≤ x := by linarith
  subst hY2
  have h5 : N1 ^ 5 ≤ x ^ 18 := by
    calc N1 ^ 5 ≤ x ^ 5 := by gcongr
      _ ≤ x ^ 18 := pow_le_pow_right₀ hx (by norm_num)
  have h3 : k ^ 3 ≤ x ^ 18 := by
    calc k ^ 3 ≤ (x ^ 6) ^ 3 := by gcongr
      _ = x ^ 18 := by ring
  have h48 : 1 ≤ x ^ 48 := one_le_pow₀ hx
  calc DI * Np * x ^ 26 * (N1 ^ 5 + k ^ 3) * lb + 1
      ≤ DI * (40 * x ^ 3) * x ^ 26 * (x ^ 18 + x ^ 18) * (4 * x) + 1 := by gcongr
    _ = 320 * DI * x ^ 48 + 1 := by ring
    _ ≤ 320 * DI * x ^ 48 + x ^ 48 := by linarith
    _ = (320 * DI + 1) * x ^ 48 := by ring
    _ ≤ x * x ^ 48 := mul_le_mul_of_nonneg_right hDI (by positivity)
    _ = x ^ 49 := by ring
end Formalism.MainNotions.AuxBlock8.Pf

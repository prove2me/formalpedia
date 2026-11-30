-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.height_bound_product_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:51:11.718146+00:00
-- url     : https://prove2.me/submissions/e3e791e2-9e37-46ab-a77c-7ff12d03778f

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
theorem _root_.solution (x kI k N n' Q4 DI c Y E1 E2 b' : ℝ) (hx : 7 ≤ x) (hkI0 : 0 ≤ kI) (hk0 : 0 ≤ k) (hN0 : 0 ≤ N)
    (hn0 : 0 ≤ n') (hQ0 : 0 ≤ Q4) (hDI0 : 0 ≤ DI) (hc0 : 0 ≤ c) (hE1 : 1 ≤ E1) (hkI : kI ≤ x) (hk : k ≤ x ^ 6)
    (hN : N ≤ x ^ 3) (hn : n' ≤ x ^ 3) (hQ : Q4 ≤ E2) (hDI : DI ≤ x ^ 49) (hc : c ≤ 16 * x ^ 6 * E1) (hY : Y = x ^ 13)
    (hb : x ^ 86 * (E2 * E1) ≤ b') :
    kI * k ^ 3 * N * Q4 * (8 * (DI + 1) + N * c + n' * c) * Y ≤ b' := by
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  subst hY
  have hE2 : 0 ≤ E2 := le_trans hQ0 hQ
  have h3 : k ^ 3 ≤ x ^ 18 := by
    calc k ^ 3 ≤ (x ^ 6) ^ 3 := by gcongr
      _ = x ^ 18 := by ring
  have h49 : 1 ≤ x ^ 49 := one_le_pow₀ hx1
  have h9 : x ^ 9 ≤ x ^ 49 := pow_le_pow_right₀ hx1 (by norm_num)
  have hxx : 48 ≤ x ^ 2 := by nlinarith
  have inner : 8 * (DI + 1) + N * c + n' * c ≤ x ^ 51 * E1 := by
    have a1 : N * c ≤ x ^ 3 * (16 * x ^ 6 * E1) := by gcongr
    have a2 : n' * c ≤ x ^ 3 * (16 * x ^ 6 * E1) := by gcongr
    have a3 : 8 * (DI + 1) ≤ 16 * x ^ 49 * E1 := by nlinarith
    have a4 : x ^ 3 * (16 * x ^ 6 * E1) = 16 * x ^ 9 * E1 := by ring
    have a5 : 16 * x ^ 9 * E1 ≤ 16 * x ^ 49 * E1 := by gcongr
    have a6 : 48 * x ^ 49 * E1 ≤ x ^ 2 * x ^ 49 * E1 := by gcongr
    have a7 : x ^ 2 * x ^ 49 * E1 = x ^ 51 * E1 := by ring
    linarith
  have inner0 : 0 ≤ 8 * (DI + 1) + N * c + n' * c := by positivity
  calc kI * k ^ 3 * N * Q4 * (8 * (DI + 1) + N * c + n' * c) * x ^ 13
      ≤ x * x ^ 18 * x ^ 3 * E2 * (x ^ 51 * E1) * x ^ 13 := by gcongr
    _ = x ^ 86 * (E2 * E1) := by ring
    _ ≤ b' := hb
end Formalism.MainNotions.AuxBlock8.Pf

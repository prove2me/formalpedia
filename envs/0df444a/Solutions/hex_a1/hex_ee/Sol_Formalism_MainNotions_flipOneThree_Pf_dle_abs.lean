-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.dle_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:11:51.58465+00:00
-- url     : https://prove2.me/submissions/e5115a8f-068e-437c-86b2-6639b56f5507

import Definitions.hex_b5.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NumBase
import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (CA CH N ns N1 k Y L lg la u0 k1 Dp : ℝ) (hCA : 0 < CA) (hCH : 8 * CA + 93 ≤ CH) (hN : 2 ≤ N)
    (hns0 : 0 ≤ ns) (hns : ns ≤ N) (hN1 : 1 ≤ N1) (sq_level_le_degree : N1 ^ 2 ≤ k) (hNk : N ≤ k) (hk : 5 ≤ k) (hY : 1 ≤ Y)
    (hL : 1 ≤ L) (hlg0 : 0 ≤ lg) (hlg : lg ≤ 3 * L) (hla0 : 0 ≤ la) (hla : la ≤ 2 * L)
    (hu0 : u0 ≤ (k + 1) * lg + 1) (hk1 : k1 ≤ (k - 1) ^ 2 * lg + 1)
    (hD : CH * N * Y ^ 2 * (N1 ^ 5 + k ^ 3) * L ≤ Dp) :
    2 * ((ns * (CA * Y ^ 2 * N1 ^ 2 * k ^ 2 * lg + 2 * (2 * N * k * la)) + 4 * (2 * N * k * la)) + 4 * N * u0) +
      N * k1 ≤ Dp := by
  have hN0 : 0 ≤ N := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hN10 : 0 ≤ N1 := by linarith
  have hY2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
  have hNL : 0 ≤ N * L := mul_nonneg hN0 hL0
  have hk2 : k ^ 2 ≤ Y ^ 2 * k ^ 3 := by
    have h1 : (1 : ℝ) ≤ Y ^ 2 * k := one_le_mul_of_one_le_of_one_le hY2 (by linarith)
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ k ^ 2)
    calc k ^ 2 = k ^ 2 * 1 := by ring
      _ ≤ k ^ 2 * (Y ^ 2 * k) := this
      _ = _ := by ring
  have hk1' : k ≤ k ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  set P := N * Y ^ 2 * k ^ 3 * L with hP
  have hP0 : 0 ≤ P := by positivity
  have hB : N * k ^ 2 * L ≤ P := by
    have := mul_le_mul_of_nonneg_left hk2 hNL
    calc N * k ^ 2 * L = N * L * k ^ 2 := by ring
      _ ≤ N * L * (Y ^ 2 * k ^ 3) := this
      _ = P := by rw [hP]; ring
  have hA : N * k * L ≤ P := by
    have := mul_le_mul_of_nonneg_left hk1' hNL
    calc N * k * L = N * L * k := by ring
      _ ≤ N * L * k ^ 2 := this
      _ = N * k ^ 2 * L := by ring
      _ ≤ P := hB
  have t1 : ns * (CA * Y ^ 2 * N1 ^ 2 * k ^ 2 * lg) ≤ 3 * CA * P := by
    calc ns * (CA * Y ^ 2 * N1 ^ 2 * k ^ 2 * lg) ≤ N * (CA * Y ^ 2 * k * k ^ 2 * (3 * L)) := by gcongr
      _ = 3 * CA * P := by rw [hP]; ring
  have t2 : ns * (2 * (2 * N * k * la)) ≤ 8 * P := by
    calc ns * (2 * (2 * N * k * la)) ≤ N * (2 * (2 * k * k * (2 * L))) := by gcongr
      _ = 8 * (N * k ^ 2 * L) := by ring
      _ ≤ 8 * P := by linarith
  have t3 : 4 * (2 * N * k * la) ≤ 16 * P := by
    calc 4 * (2 * N * k * la) ≤ 4 * (2 * N * k * (2 * L)) := by gcongr
      _ = 16 * (N * k * L) := by ring
      _ ≤ 16 * P := by linarith
  have hkL : 0 ≤ k * L := mul_nonneg hk0 hL0
  have t4 : 4 * N * u0 ≤ 16 * P := by
    have h1 : u0 ≤ 4 * (k * L) := by
      have h2 : (k + 1) * lg ≤ (k + 1) * (3 * L) := by gcongr
      have h3 : 4 * L ≤ k * L := by
        have := mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ k) hL0
        linarith
      nlinarith
    calc 4 * N * u0 ≤ 4 * N * (4 * (k * L)) := by gcongr
      _ = 16 * (N * k * L) := by ring
      _ ≤ 16 * P := by linarith
  have t5 : N * k1 ≤ 4 * P := by
    have h1 : k1 ≤ 4 * (k ^ 2 * L) := by
      have h2 : (k - 1) ^ 2 ≤ k ^ 2 := by nlinarith
      have h3 : (k - 1) ^ 2 * lg ≤ k ^ 2 * (3 * L) := by
        have h0 : (0 : ℝ) ≤ (k - 1) ^ 2 := by positivity
        gcongr
      have h4 : 1 ≤ k ^ 2 * L := one_le_mul_of_one_le_of_one_le (by nlinarith) hL
      linarith
    calc N * k1 ≤ N * (4 * (k ^ 2 * L)) := by gcongr
      _ = 4 * (N * k ^ 2 * L) := by ring
      _ ≤ 4 * P := by linarith
  have hfin : (8 * CA + 93) * P ≤ Dp := by
    have h1 : (8 * CA + 93) * P ≤ CH * P := mul_le_mul_of_nonneg_right hCH hP0
    have h2 : CH * P ≤ CH * N * Y ^ 2 * (N1 ^ 5 + k ^ 3) * L := by
      have hCH0 : 0 ≤ CH := by linarith
      have h5 : (0 : ℝ) ≤ N1 ^ 5 := by positivity
      have : k ^ 3 ≤ N1 ^ 5 + k ^ 3 := by linarith
      calc CH * P = CH * N * Y ^ 2 * k ^ 3 * L := by rw [hP]; ring
        _ ≤ CH * N * Y ^ 2 * (N1 ^ 5 + k ^ 3) * L := by gcongr
    linarith
  have hCAP : 0 ≤ CA * P := mul_nonneg hCA.le hP0
  have e : 2 * ((ns * (CA * Y ^ 2 * N1 ^ 2 * k ^ 2 * lg + 2 * (2 * N * k * la)) + 4 * (2 * N * k * la)) +
      4 * N * u0) + N * k1 =
      2 * ((ns * (CA * Y ^ 2 * N1 ^ 2 * k ^ 2 * lg) + ns * (2 * (2 * N * k * la)) + 4 * (2 * N * k * la)) +
      4 * N * u0) + N * k1 := by ring
  rw [e]
  nlinarith
end Formalism.MainNotions.flipOneThree.Pf

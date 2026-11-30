-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.hardSlope_eq_clipped
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:31:18.474844+00:00
-- url     : https://prove2.me/submissions/8c74d587-b89b-425e-9205-9fb4af0c36ef

import Definitions.hex_e4.hex_70.Def_V7_Proofs_Stage6StrictDeterministic_HSelection
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_c5.hex_c1.Def_V7_Proofs_Stage6StrictDeterministic_ScalarHard

set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution {eps H z : ℝ} (hH : 0 < H) :
    hardSlope eps H z = (2 * eps) * clippedCoordinate H z := by
  unfold hardSlope clippedCoordinate
  split_ifs with hzH hz3
  · have hzdiv : z / H ≤ 1 := (div_le_one hH).mpr hzH
    have ha : z / H - 2 ≤ -1 := by linarith
    have hmax : max (-1) (z / H - 2) = -1 := max_eq_left ha
    have hmin : min 1 (-1 : ℝ) = -1 := min_eq_right (by norm_num)
    rw [hmax, hmin]
    ring
  · have hHlt : H < z := lt_of_not_ge hzH
    have hzdiv_lower : -1 < z / H - 2 := by
      have := (one_lt_div hH).mpr hHlt
      linarith
    have hzdiv_upper : z / H - 2 ≤ 1 := by
      exact (sub_le_iff_le_add).mpr ((div_le_iff₀ hH).mpr (by linarith))
    have hmax : max (-1) (z / H - 2) = z / H - 2 :=
      max_eq_right hzdiv_lower.le
    have hmin : min 1 (z / H - 2) = z / H - 2 :=
      min_eq_right hzdiv_upper
    rw [hmax, hmin]
  · have h3lt : 3 * H < z := lt_of_not_ge hz3
    have hzdiv : 1 < z / H - 2 := by
      have := (lt_div_iff₀ hH).mpr h3lt
      linarith
    have hmax : max (-1) (z / H - 2) = z / H - 2 :=
      max_eq_right (by linarith)
    have hmin : min 1 (z / H - 2) = 1 := min_eq_left hzdiv.le
    rw [hmax, hmin]
    ring
end V7.Stage6StrictDeterministic

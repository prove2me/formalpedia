-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:14:01.95302+00:00
-- url     : https://prove2.me/submissions/b722d69b-3ee9-43ea-a7c1-a03d0941f65d

import Theorems.hex_66.hex_b6.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g4_r0
import Theorems.hex_a6.hex_31.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g4_r10
import Theorems.hex_a7.hex_01.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g4_r110
import Theorems.hex_64.hex_ba.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g4_r1110
import Theorems.hex_7e.hex_40.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g4_r11110
import Theorems.hex_0e.hex_2a.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g4_r111110
import Theorems.hex_54.hex_c5.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g4_r1111110
import Theorems.hex_a1.hex_7c.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g4_r1111111
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 9 → Fin 4 → ℚ := ![![(49/100:ℚ), (639/1600:ℚ), (97/1600:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (639/1600:ℚ), (129/1600:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (41/100:ℚ), (1/20:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (7/200:ℚ), (7/200:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (1/25:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (639/1600:ℚ), (81/1600:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (639/1600:ℚ), (113/1600:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (2/5:ℚ), (1/20:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (11/25:ℚ), (3/100:ℚ), (3/100:ℚ)]]
      let A : Fin 9 → Fin 3 → ℚ := ![![(11029699/100000000:ℚ), (44195757/100000000:ℚ), (2798409/6250000:ℚ)], ![(11029699/100000000:ℚ), (42195757/100000000:ℚ), (2923409/6250000:ℚ)], ![(9967199/100000000:ℚ), (45258257/100000000:ℚ), (2798409/6250000:ℚ)], ![(6967199/100000000:ℚ), (46758257/100000000:ℚ), (2892159/6250000:ℚ)], ![(6967199/100000000:ℚ), (46258257/100000000:ℚ), (2923409/6250000:ℚ)], ![(161/1600:ℚ), (719/1600:ℚ), (9/20:ℚ)], ![(161/1600:ℚ), (687/1600:ℚ), (47/100:ℚ)], ![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ)], ![(3/50:ℚ), (47/100:ℚ), (47/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 9,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hxLo : ((-1:ℚ):ℝ)≤x := by simpa using (abs_le.mp hx).1
  have hxHi : x≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hx).2
  have hyLo : ((-1:ℚ):ℝ)≤y := by simpa using (abs_le.mp hy).1
  have hyHi : y≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hy).2
  rcases le_total x ((0:ℚ):ℝ) with half | half
  · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g4_r0 x y ⟨hxLo,half⟩ ⟨hyLo,hyHi⟩
  · rcases le_total y ((0:ℚ):ℝ) with half1 | half1
    · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g4_r10 x y ⟨half,hxHi⟩ ⟨hyLo,half1⟩
    · rcases le_total x ((1/2:ℚ):ℝ) with half11 | half11
      · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g4_r110 x y ⟨half,half11⟩ ⟨half1,hyHi⟩
      · rcases le_total y ((1/2:ℚ):ℝ) with half111 | half111
        · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g4_r1110 x y ⟨half11,hxHi⟩ ⟨half1,half111⟩
        · rcases le_total x ((3/4:ℚ):ℝ) with half1111 | half1111
          · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g4_r11110 x y ⟨half11,half1111⟩ ⟨half111,hyHi⟩
          · rcases le_total y ((3/4:ℚ):ℝ) with half11111 | half11111
            · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g4_r111110 x y ⟨half1111,hxHi⟩ ⟨half111,half11111⟩
            · rcases le_total x ((7/8:ℚ):ℝ) with half111111 | half111111
              · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g4_r1111110 x y ⟨half1111,half111111⟩ ⟨half11111,hyHi⟩
              · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g4_r1111111 x y ⟨half111111,hxHi⟩ ⟨half11111,hyHi⟩

#print axioms solution

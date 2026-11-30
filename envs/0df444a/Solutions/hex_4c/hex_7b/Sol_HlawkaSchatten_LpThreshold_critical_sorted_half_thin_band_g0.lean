-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:13:55.347778+00:00
-- url     : https://prove2.me/submissions/c58578d3-8aad-454e-a265-0ba2cfa0c265

import Theorems.hex_39.hex_02.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g0_r0
import Theorems.hex_97.hex_7d.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g0_r10
import Theorems.hex_2c.hex_2d.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g0_r110
import Theorems.hex_36.hex_1b.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g0_r1110
import Theorems.hex_36.hex_5e.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g0_r11110
import Theorems.hex_41.hex_bd.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g0_r11111
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 12 → Fin 4 → ℚ := ![![(49/100:ℚ), (339/800:ℚ), (57/800:ℚ), (3/200:ℚ)], ![(49/100:ℚ), (339/800:ℚ), (29/400:ℚ), (11/800:ℚ)], ![(49/100:ℚ), (171/400:ℚ), (29/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (351/800:ℚ), (9/160:ℚ), (3/200:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (9/160:ℚ), (11/800:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (3/50:ℚ), (1/100:ℚ)], ![(79/160:ℚ), (339/800:ℚ), (29/400:ℚ), (1/100:ℚ)], ![(79/160:ℚ), (11/25:ℚ), (9/160:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (339/800:ℚ), (49/800:ℚ), (3/200:ℚ)], ![(1/2:ℚ), (339/800:ℚ), (53/800:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (343/800:ℚ), (9/160:ℚ), (3/200:ℚ)], ![(1/2:ℚ), (347/800:ℚ), (9/160:ℚ), (1/100:ℚ)]]
      let A : Fin 12 → Fin 3 → ℚ := ![![(86037/1000000:ℚ), (174587/400000:ℚ), (954991/2000000:ℚ)], ![(86037/1000000:ℚ), (174087/400000:ℚ), (957491/2000000:ℚ)], ![(82287/1000000:ℚ), (174087/400000:ℚ), (964991/2000000:ℚ)], ![(71037/1000000:ℚ), (180587/400000:ℚ), (954991/2000000:ℚ)], ![(69787/1000000:ℚ), (180587/400000:ℚ), (957491/2000000:ℚ)], ![(69787/1000000:ℚ), (179087/400000:ℚ), (964991/2000000:ℚ)], ![(131787/1600000:ℚ), (276687/640000:ℚ), (1552991/3200000:ℚ)], ![(105787/1600000:ℚ), (287087/640000:ℚ), (1552991/3200000:ℚ)], ![(61/800:ℚ), (351/800:ℚ), (97/200:ℚ)], ![(61/800:ℚ), (347/800:ℚ), (49/100:ℚ)], ![(57/800:ℚ), (71/160:ℚ), (97/200:ℚ)], ![(53/800:ℚ), (71/160:ℚ), (49/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 12,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hxLo : ((-1:ℚ):ℝ)≤x := by simpa using (abs_le.mp hx).1
  have hxHi : x≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hx).2
  have hyLo : ((-1:ℚ):ℝ)≤y := by simpa using (abs_le.mp hy).1
  have hyHi : y≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hy).2
  rcases le_total y ((0:ℚ):ℝ) with half | half
  · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g0_r0 x y ⟨hxLo,hxHi⟩ ⟨hyLo,half⟩
  · rcases le_total x ((0:ℚ):ℝ) with half1 | half1
    · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g0_r10 x y ⟨hxLo,half1⟩ ⟨half,hyHi⟩
    · rcases le_total y ((1/2:ℚ):ℝ) with half11 | half11
      · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g0_r110 x y ⟨half1,hxHi⟩ ⟨half,half11⟩
      · rcases le_total x ((1/2:ℚ):ℝ) with half111 | half111
        · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g0_r1110 x y ⟨half1,half111⟩ ⟨half11,hyHi⟩
        · rcases le_total y ((3/4:ℚ):ℝ) with half1111 | half1111
          · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g0_r11110 x y ⟨half111,hxHi⟩ ⟨half11,half1111⟩
          · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g0_r11111 x y ⟨half111,hxHi⟩ ⟨half1111,hyHi⟩

#print axioms solution

-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:14:03.687205+00:00
-- url     : https://prove2.me/submissions/c2fbe040-6ec5-4b9b-a578-d2a2b3b5b4a6

import Theorems.hex_92.hex_82.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g5_r0
import Theorems.hex_d7.hex_fb.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g5_r10
import Theorems.hex_67.hex_73.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g5_r110
import Theorems.hex_90.hex_36.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g5_r1110
import Theorems.hex_51.hex_a0.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g5_r11110
import Theorems.hex_57.hex_ca.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g5_r11111
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 7 → Fin 4 → ℚ := ![![(49/100:ℚ), (339/800:ℚ), (53/800:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (339/800:ℚ), (57/800:ℚ), (3/200:ℚ)], ![(49/100:ℚ), (347/800:ℚ), (9/160:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (351/800:ℚ), (9/160:ℚ), (3/200:ℚ)], ![(1/2:ℚ), (339/800:ℚ), (9/160:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (339/800:ℚ), (49/800:ℚ), (3/200:ℚ)], ![(1/2:ℚ), (343/800:ℚ), (9/160:ℚ), (3/200:ℚ)]]
      let A : Fin 7 → Fin 3 → ℚ := ![![(4301407/50000000:ℚ), (1760679/4000000:ℚ), (47380211/100000000:ℚ)], ![(4301407/50000000:ℚ), (1740679/4000000:ℚ), (47880211/100000000:ℚ)], ![(3801407/50000000:ℚ), (1800679/4000000:ℚ), (47380211/100000000:ℚ)], ![(3551407/50000000:ℚ), (1800679/4000000:ℚ), (47880211/100000000:ℚ)], ![(61/800:ℚ), (71/160:ℚ), (12/25:ℚ)], ![(61/800:ℚ), (351/800:ℚ), (97/200:ℚ)], ![(57/800:ℚ), (71/160:ℚ), (97/200:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 7,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hxLo : ((-1:ℚ):ℝ)≤x := by simpa using (abs_le.mp hx).1
  have hxHi : x≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hx).2
  have hyLo : ((-1:ℚ):ℝ)≤y := by simpa using (abs_le.mp hy).1
  have hyHi : y≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hy).2
  rcases le_total y ((0:ℚ):ℝ) with half | half
  · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g5_r0 x y ⟨hxLo,hxHi⟩ ⟨hyLo,half⟩
  · rcases le_total x ((0:ℚ):ℝ) with half1 | half1
    · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g5_r10 x y ⟨hxLo,half1⟩ ⟨half,hyHi⟩
    · rcases le_total y ((1/2:ℚ):ℝ) with half11 | half11
      · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g5_r110 x y ⟨half1,hxHi⟩ ⟨half,half11⟩
      · rcases le_total x ((1/2:ℚ):ℝ) with half111 | half111
        · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g5_r1110 x y ⟨half1,half111⟩ ⟨half11,hyHi⟩
        · rcases le_total y ((3/4:ℚ):ℝ) with half1111 | half1111
          · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g5_r11110 x y ⟨half111,hxHi⟩ ⟨half11,half1111⟩
          · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g5_r11111 x y ⟨half111,hxHi⟩ ⟨half1111,hyHi⟩

#print axioms solution

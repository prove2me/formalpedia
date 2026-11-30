-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:13:58.510914+00:00
-- url     : https://prove2.me/submissions/e940ccdd-b25e-490b-98b2-719d3bf2d5a9

import Theorems.hex_67.hex_c4.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g2_r0
import Theorems.hex_f2.hex_5c.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g2_r10
import Theorems.hex_5c.hex_cd.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g2_r110
import Theorems.hex_6a.hex_88.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g2_r1110
import Theorems.hex_2a.hex_59.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g2_r11110
import Theorems.hex_5b.hex_d7.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g2_r111110
import Theorems.hex_2a.hex_41.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g2_r1111110
import Theorems.hex_cd.hex_b5.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g2_r1111111
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (163/400:ℚ), (29/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (167/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (1/25:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (1/20:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (159/400:ℚ), (29/400:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (163/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (11/25:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (11/25:ℚ), (1/25:ℚ), (1/50:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(5110809/50000000:ℚ), (43113941/100000000:ℚ), (46664441/100000000:ℚ)], ![(4610809/50000000:ℚ), (43113941/100000000:ℚ), (47664441/100000000:ℚ)], ![(3485809/50000000:ℚ), (46363941/100000000:ℚ), (46664441/100000000:ℚ)], ![(3485809/50000000:ℚ), (45363941/100000000:ℚ), (47664441/100000000:ℚ)], ![(41/400:ℚ), (171/400:ℚ), (47/100:ℚ)], ![(37/400:ℚ), (171/400:ℚ), (12/25:ℚ)], ![(3/50:ℚ), (47/100:ℚ), (47/100:ℚ)], ![(3/50:ℚ), (23/50:ℚ), (12/25:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hxLo : ((-1:ℚ):ℝ)≤x := by simpa using (abs_le.mp hx).1
  have hxHi : x≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hx).2
  have hyLo : ((-1:ℚ):ℝ)≤y := by simpa using (abs_le.mp hy).1
  have hyHi : y≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hy).2
  rcases le_total x ((0:ℚ):ℝ) with half | half
  · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g2_r0 x y ⟨hxLo,half⟩ ⟨hyLo,hyHi⟩
  · rcases le_total y ((0:ℚ):ℝ) with half1 | half1
    · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g2_r10 x y ⟨half,hxHi⟩ ⟨hyLo,half1⟩
    · rcases le_total x ((1/2:ℚ):ℝ) with half11 | half11
      · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g2_r110 x y ⟨half,half11⟩ ⟨half1,hyHi⟩
      · rcases le_total y ((1/2:ℚ):ℝ) with half111 | half111
        · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g2_r1110 x y ⟨half11,hxHi⟩ ⟨half1,half111⟩
        · rcases le_total y ((3/4:ℚ):ℝ) with half1111 | half1111
          · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g2_r11110 x y ⟨half11,hxHi⟩ ⟨half111,half1111⟩
          · rcases le_total x ((3/4:ℚ):ℝ) with half11111 | half11111
            · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g2_r111110 x y ⟨half11,half11111⟩ ⟨half1111,hyHi⟩
            · rcases le_total y ((7/8:ℚ):ℝ) with half111111 | half111111
              · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g2_r1111110 x y ⟨half11111,hxHi⟩ ⟨half1111,half111111⟩
              · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g2_r1111111 x y ⟨half11111,hxHi⟩ ⟨half111111,hyHi⟩

#print axioms solution

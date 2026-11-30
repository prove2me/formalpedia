-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g6
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:14:05.142874+00:00
-- url     : https://prove2.me/submissions/088a9105-e723-4283-b715-830e4d45b7fa

import Theorems.hex_16.hex_44.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g6_r0
import Theorems.hex_92.hex_b6.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g6_r10
import Theorems.hex_2e.hex_53.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g6_r110
import Theorems.hex_4e.hex_15.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g6_r111
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (167/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (339/800:ℚ), (53/800:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (339/800:ℚ), (29/400:ℚ), (11/800:ℚ)], ![(79/160:ℚ), (339/800:ℚ), (29/400:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (163/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (167/400:ℚ), (29/400:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (339/800:ℚ), (9/160:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (339/800:ℚ), (53/800:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(9221053/100000000:ℚ), (4347231/10000000:ℚ), (47306637/100000000:ℚ)], ![(8596053/100000000:ℚ), (4409731/10000000:ℚ), (47306637/100000000:ℚ)], ![(8596053/100000000:ℚ), (4347231/10000000:ℚ), (47931637/100000000:ℚ)], ![(13171053/160000000:ℚ), (6912231/16000000:ℚ), (77706637/160000000:ℚ)], ![(37/400:ℚ), (171/400:ℚ), (12/25:ℚ)], ![(33/400:ℚ), (171/400:ℚ), (49/100:ℚ)], ![(61/800:ℚ), (71/160:ℚ), (12/25:ℚ)], ![(61/800:ℚ), (347/800:ℚ), (49/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hxLo : ((-1:ℚ):ℝ)≤x := by simpa using (abs_le.mp hx).1
  have hxHi : x≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hx).2
  have hyLo : ((-1:ℚ):ℝ)≤y := by simpa using (abs_le.mp hy).1
  have hyHi : y≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hy).2
  rcases le_total y ((0:ℚ):ℝ) with half | half
  · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g6_r0 x y ⟨hxLo,hxHi⟩ ⟨hyLo,half⟩
  · rcases le_total x ((0:ℚ):ℝ) with half1 | half1
    · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g6_r10 x y ⟨hxLo,half1⟩ ⟨half,hyHi⟩
    · rcases le_total y ((1/2:ℚ):ℝ) with half11 | half11
      · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g6_r110 x y ⟨half1,hxHi⟩ ⟨half,half11⟩
      · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g6_r111 x y ⟨half1,hxHi⟩ ⟨half11,hyHi⟩

#print axioms solution

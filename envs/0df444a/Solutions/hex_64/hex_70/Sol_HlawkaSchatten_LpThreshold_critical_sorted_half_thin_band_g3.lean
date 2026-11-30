-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:14:00.222925+00:00
-- url     : https://prove2.me/submissions/0592fadd-df5b-45f8-99fa-780a7585a7f2

import Theorems.hex_f3.hex_7f.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g3_r0
import Theorems.hex_6c.hex_73.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g3_r10
import Theorems.hex_64.hex_53.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g3_r110
import Theorems.hex_24.hex_7d.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g3_r1110
import Theorems.hex_9b.hex_2e.Thm_HlawkaSchatten_LpThreshold_critical_sorted_half_thin_band_g3_r1111
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (77/200:ℚ), (21/200:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (77/200:ℚ), (23/200:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (167/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (171/400:ℚ), (29/400:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (77/200:ℚ), (19/200:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (77/200:ℚ), (21/200:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (163/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (167/400:ℚ), (29/400:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(1247401/10000000:ℚ), (40251179/100000000:ℚ), (47274811/100000000:ℚ)], ![(1247401/10000000:ℚ), (39251179/100000000:ℚ), (48274811/100000000:ℚ)], ![(922401/10000000:ℚ), (43501179/100000000:ℚ), (47274811/100000000:ℚ)], ![(822401/10000000:ℚ), (43501179/100000000:ℚ), (48274811/100000000:ℚ)], ![(23/200:ℚ), (81/200:ℚ), (12/25:ℚ)], ![(23/200:ℚ), (79/200:ℚ), (49/100:ℚ)], ![(37/400:ℚ), (171/400:ℚ), (12/25:ℚ)], ![(33/400:ℚ), (171/400:ℚ), (49/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hxLo : ((-1:ℚ):ℝ)≤x := by simpa using (abs_le.mp hx).1
  have hxHi : x≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hx).2
  have hyLo : ((-1:ℚ):ℝ)≤y := by simpa using (abs_le.mp hy).1
  have hyHi : y≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hy).2
  rcases le_total y ((0:ℚ):ℝ) with half | half
  · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g3_r0 x y ⟨hxLo,hxHi⟩ ⟨hyLo,half⟩
  · rcases le_total x ((0:ℚ):ℝ) with half1 | half1
    · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g3_r10 x y ⟨hxLo,half1⟩ ⟨half,hyHi⟩
    · rcases le_total y ((1/2:ℚ):ℝ) with half11 | half11
      · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g3_r110 x y ⟨half1,hxHi⟩ ⟨half,half11⟩
      · rcases le_total x ((1/2:ℚ):ℝ) with half111 | half111
        · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g3_r1110 x y ⟨half1,half111⟩ ⟨half11,hyHi⟩
        · exact HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g3_r1111 x y ⟨half111,hxHi⟩ ⟨half11,hyHi⟩

#print axioms solution

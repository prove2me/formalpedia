-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_0
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T20:56:30.577121+00:00
-- url     : https://prove2.me/submissions/9e4f34b3-0771-43c8-b10f-e8401a408d96
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_4e.hex_ff.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_0_r00
import Theorems.hex_a5.hex_56.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_0_r01
import Theorems.hex_46.hex_f8.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_0_r10
import Theorems.hex_b9.hex_7c.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_0_r11
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (69/1600:ℚ), (27/1600:ℚ)], ![(303/640:ℚ), (303/640:ℚ), (69/1600:ℚ), (1/100:ℚ)], ![(773/1600:ℚ), (71/160:ℚ), (69/1600:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (29/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (69/1600:ℚ), (37/1600:ℚ)], ![(49/100:ℚ), (9/20:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (49/100:ℚ), (1/100:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(36513321/500000000:ℚ), (230244219/500000000:ℚ), (11662123/25000000:ℚ)], ![(2396527/40000000:ℚ), (468791451/1000000000:ℚ), (235647687/500000000:ℚ)], ![(14979571/250000000:ℚ), (468340697/1000000000:ℚ), (471741019/1000000000:ℚ)], ![(53057907/1000000000:ℚ), (117912803/250000000:ℚ), (475290881/1000000000:ℚ)], ![(18271309/250000000:ℚ), (57558113/125000000:ℚ), (23322493/50000000:ℚ)], ![(33076793/500000000:ℚ), (116590201/250000000:ℚ), (46748561/100000000:ℚ)], ![(13230907/200000000:ℚ), (461680859/1000000000:ℚ), (236082303/500000000:ℚ)], ![(29972379/500000000:ℚ), (234841369/500000000:ℚ), (58796563/125000000:ℚ)], ![(26527117/500000000:ℚ), (18591521/40000000:ℚ), (482157741/1000000000:ℚ)], ![(19989949/1000000000:ℚ), (489867571/1000000000:ℚ), (6126781/12500000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hxLo : ((-1:ℚ):ℝ)≤x := by simpa using (abs_le.mp hx).1
  have hxHi : x≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hx).2
  have hyLo : ((-1:ℚ):ℝ)≤y := by simpa using (abs_le.mp hy).1
  have hyHi : y≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hy).2
  rcases le_total y ((0:ℚ):ℝ) with half | half
  · rcases le_total x ((0:ℚ):ℝ) with half0 | half0
    · exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_0_r00 x y ⟨hxLo,half0⟩ ⟨hyLo,half⟩
    · exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_0_r01 x y ⟨half0,hxHi⟩ ⟨hyLo,half⟩
  · rcases le_total x ((0:ℚ):ℝ) with half1 | half1
    · exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_0_r10 x y ⟨hxLo,half1⟩ ⟨half,hyHi⟩
    · exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_0_r11 x y ⟨half1,hxHi⟩ ⟨half,hyHi⟩

#print axioms solution

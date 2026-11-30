-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T20:56:44.764958+00:00
-- url     : https://prove2.me/submissions/b46bcab3-0a1d-4bb5-9d2d-726a34a1d09c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_af.hex_8e.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_2_r0
import Theorems.hex_9f.hex_2e.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_2_r10
import Theorems.hex_42.hex_c9.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_2_r11
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (321/800:ℚ), (79/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (167/400:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (671/1600:ℚ), (33/400:ℚ), (9/320:ℚ)], ![(47/100:ℚ), (671/1600:ℚ), (161/1600:ℚ), (1/100:ℚ)], ![(389/800:ℚ), (321/800:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(781/1600:ℚ), (671/1600:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (33/400:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (79/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (167/400:ℚ), (33/400:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(3175287/25000000:ℚ), (422966803/1000000000:ℚ), (450021717/1000000000:ℚ)], ![(127877991/1000000000:ℚ), (403133553/1000000000:ℚ), (58623557/125000000:ℚ)], ![(22180207/200000000:ℚ), (109083047/250000000:ℚ), (452766777/1000000000:ℚ)], ![(109143043/1000000000:ℚ), (109196929/250000000:ℚ), (454069241/1000000000:ℚ)], ![(109927381/1000000000:ℚ), (421358783/1000000000:ℚ), (117178459/250000000:ℚ)], ![(6934579/62500000:ℚ), (85639579/200000000:ℚ), (460848841/1000000000:ℚ)], ![(92050901/1000000000:ℚ), (42550079/100000000:ℚ), (482448309/1000000000:ℚ)], ![(53717079/500000000:ℚ), (425004009/1000000000:ℚ), (467561833/1000000000:ℚ)], ![(10817041/100000000:ℚ), (408008231/1000000000:ℚ), (483821359/1000000000:ℚ)], ![(23003049/250000000:ℚ), (423385413/1000000000:ℚ), (484602391/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hxLo : ((-1:ℚ):ℝ)≤x := by simpa using (abs_le.mp hx).1
  have hxHi : x≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hx).2
  have hyLo : ((-1:ℚ):ℝ)≤y := by simpa using (abs_le.mp hy).1
  have hyHi : y≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hy).2
  rcases le_total y ((0:ℚ):ℝ) with half | half
  · exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_2_r0 x y ⟨hxLo,hxHi⟩ ⟨hyLo,half⟩
  · rcases le_total x ((0:ℚ):ℝ) with half1 | half1
    · exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_2_r10 x y ⟨hxLo,half1⟩ ⟨half,hyHi⟩
    · exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_2_r11 x y ⟨half1,hxHi⟩ ⟨half,hyHi⟩

#print axioms solution

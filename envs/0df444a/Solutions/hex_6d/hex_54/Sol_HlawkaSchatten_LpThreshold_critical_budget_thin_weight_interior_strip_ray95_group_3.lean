-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T20:56:50.559556+00:00
-- url     : https://prove2.me/submissions/b000e5d4-a7c4-45ba-bceb-e262ff40e2e7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ab.hex_40.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_3_r0
import Theorems.hex_5c.hex_c7.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_3_r1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (673/1600:ℚ), (127/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (673/1600:ℚ), (33/400:ℚ), (43/1600:ℚ)], ![(47/100:ℚ), (7/16:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (71/160:ℚ), (9/160:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (71/160:ℚ), (61/800:ℚ), (1/100:ℚ)], ![(779/1600:ℚ), (673/1600:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (673/1600:ℚ), (19/320:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (673/1600:ℚ), (127/1600:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (29/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (9/160:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(108578199/1000000000:ℚ), (10873693/25000000:ℚ), (456474081/1000000000:ℚ)], ![(108610077/1000000000:ℚ), (216689373/500000000:ℚ), (458011177/1000000000:ℚ)], ![(92093857/1000000000:ℚ), (438365861/1000000000:ℚ), (234770141/500000000:ℚ)], ![(3432321/40000000:ℚ), (11291529/25000000:ℚ), (92506163/200000000:ℚ)], ![(3435389/40000000:ℚ), (444228641/1000000000:ℚ), (234943317/500000000:ℚ)], ![(18420753/200000000:ℚ), (26655923/62500000:ℚ), (481401467/1000000000:ℚ)], ![(88675871/1000000000:ℚ), (110526461/250000000:ℚ), (93843657/200000000:ℚ)], ![(44496653/500000000:ℚ), (26772019/62500000:ℚ), (48265439/100000000:ℚ)], ![(16478811/250000000:ℚ), (230753173/500000000:ℚ), (47257841/100000000:ℚ)], ![(66030079/1000000000:ℚ), (449114259/1000000000:ℚ), (242427831/500000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hxLo : ((-1:ℚ):ℝ)≤x := by simpa using (abs_le.mp hx).1
  have hxHi : x≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hx).2
  have hyLo : ((-1:ℚ):ℝ)≤y := by simpa using (abs_le.mp hy).1
  have hyHi : y≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hy).2
  rcases le_total y ((0:ℚ):ℝ) with half | half
  · exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_3_r0 x y ⟨hxLo,hxHi⟩ ⟨hyLo,half⟩
  · exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_3_r1 x y ⟨hxLo,hxHi⟩ ⟨half,hyHi⟩

#print axioms solution

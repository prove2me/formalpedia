-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_12
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T21:04:31.204+00:00
-- url     : https://prove2.me/submissions/7bbcf5fc-a05c-4f0b-b386-576d4a28d562
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_cf.hex_44.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_12_r0
import Theorems.hex_92.hex_b9.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_12_r1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(47/100:ℚ), (279/800:ℚ), (121/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (73/200:ℚ), (27/200:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (73/200:ℚ), (121/800:ℚ), (11/800:ℚ)], ![(379/800:ℚ), (73/200:ℚ), (121/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (263/800:ℚ), (121/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (279/800:ℚ), (121/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (23/200:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (27/200:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(178878993/1000000000:ℚ), (366092381/1000000000:ℚ), (227514313/500000000:ℚ)], ![(3263361/20000000:ℚ), (382558437/1000000000:ℚ), (454273513/1000000000:ℚ)], ![(16311357/100000000:ℚ), (185393891/500000000:ℚ), (58262331/125000000:ℚ)], ![(159846969/1000000000:ℚ), (369273899/1000000000:ℚ), (117719783/250000000:ℚ)], ![(287339/1600000:ℚ), (70854993/200000000:ℚ), (5826727/12500000:ℚ)], ![(19996007/125000000:ℚ), (355207347/1000000000:ℚ), (484824597/1000000000:ℚ)], ![(71838073/500000000:ℚ), (195089277/500000000:ℚ), (4661453/10000000:ℚ)], ![(71926019/500000000:ℚ), (92818911/250000000:ℚ), (242436159/500000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hxLo : ((-1:ℚ):ℝ)≤x := by simpa using (abs_le.mp hx).1
  have hxHi : x≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hx).2
  have hyLo : ((-1:ℚ):ℝ)≤y := by simpa using (abs_le.mp hy).1
  have hyHi : y≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hy).2
  rcases le_total y ((0:ℚ):ℝ) with half | half
  · exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_12_r0 x y ⟨hxLo,hxHi⟩ ⟨hyLo,half⟩
  · exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_12_r1 x y ⟨hxLo,hxHi⟩ ⟨half,hyHi⟩

#print axioms solution

-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T20:57:13.981121+00:00
-- url     : https://prove2.me/submissions/77e10379-2d53-480e-90ca-99e5ededeb1f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_6b.hex_79.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_7_r0
import Theorems.hex_11.hex_b2.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_7_r1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(47/100:ℚ), (167/400:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (673/1600:ℚ), (127/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (673/1600:ℚ), (33/400:ℚ), (43/1600:ℚ)], ![(779/1600:ℚ), (673/1600:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (159/400:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (167/400:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (673/1600:ℚ), (19/320:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (673/1600:ℚ), (127/1600:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(5563323/50000000:ℚ), (86697657/200000000:ℚ), (91049051/200000000:ℚ)], ![(108186457/1000000000:ℚ), (109121703/250000000:ℚ), (455326731/1000000000:ℚ)], ![(54143301/500000000:ℚ), (433642729/1000000000:ℚ), (458070669/1000000000:ℚ)], ![(23018443/250000000:ℚ), (213567173/500000000:ℚ), (240395941/500000000:ℚ)], ![(55639757/500000000:ℚ), (84504567/200000000:ℚ), (466197651/1000000000:ℚ)], ![(23013669/250000000:ℚ), (105988559/250000000:ℚ), (30249443/62500000:ℚ)], ![(88513207/1000000000:ℚ), (443750143/1000000000:ℚ), (9354733/20000000:ℚ)], ![(17792259/200000000:ℚ), (53324189/125000000:ℚ), (484445193/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hxLo : ((-1:ℚ):ℝ)≤x := by simpa using (abs_le.mp hx).1
  have hxHi : x≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hx).2
  have hyLo : ((-1:ℚ):ℝ)≤y := by simpa using (abs_le.mp hy).1
  have hyHi : y≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hy).2
  rcases le_total y ((0:ℚ):ℝ) with half | half
  · exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_7_r0 x y ⟨hxLo,hxHi⟩ ⟨hyLo,half⟩
  · exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_7_r1 x y ⟨hxLo,hxHi⟩ ⟨half,hyHi⟩

#print axioms solution

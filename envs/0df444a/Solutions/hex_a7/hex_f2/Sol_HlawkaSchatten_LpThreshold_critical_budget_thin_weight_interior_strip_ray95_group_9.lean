-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_9
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T20:57:24.983496+00:00
-- url     : https://prove2.me/submissions/e854e431-9487-4173-ba27-d408ecdb2e25
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_9a.hex_2b.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_9_r0
import Theorems.hex_8f.hex_fb.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_9_r1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(11/25:ℚ), (327/800:ℚ), (97/800:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (327/800:ℚ), (113/800:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (11/25:ℚ), (9/100:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (11/25:ℚ), (11/100:ℚ), (1/100:ℚ)], ![(283/640:ℚ), (283/640:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(1447/3200:ℚ), (1447/3200:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (327/800:ℚ), (73/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (327/800:ℚ), (89/800:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (663/1600:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (139/320:ℚ), (137/1600:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(74737149/500000000:ℚ), (418012557/1000000000:ℚ), (86502629/200000000:ℚ)], ![(150701029/1000000000:ℚ), (411009867/1000000000:ℚ), (27393069/62500000:ℚ)], ![(118865317/1000000000:ℚ), (13826541/31250000:ℚ), (438685371/1000000000:ℚ)], ![(119470577/1000000000:ℚ), (219666369/500000000:ℚ), (88239337/200000000:ℚ)], ![(57130789/500000000:ℚ), (444090007/1000000000:ℚ), (88329683/200000000:ℚ)], ![(23812857/250000000:ℚ), (225987773/500000000:ℚ), (226386513/500000000:ℚ)], ![(3008929/25000000:ℚ), (423858703/1000000000:ℚ), (455784137/1000000000:ℚ)], ![(24105607/200000000:ℚ), (207344693/500000000:ℚ), (464782579/1000000000:ℚ)], ![(114925269/1000000000:ℚ), (213825999/500000000:ℚ), (457422733/1000000000:ℚ)], ![(23812857/250000000:ℚ), (87508699/200000000:ℚ), (467205077/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hxLo : ((-1:ℚ):ℝ)≤x := by simpa using (abs_le.mp hx).1
  have hxHi : x≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hx).2
  have hyLo : ((-1:ℚ):ℝ)≤y := by simpa using (abs_le.mp hy).1
  have hyHi : y≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hy).2
  rcases le_total y ((0:ℚ):ℝ) with half | half
  · exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_9_r0 x y ⟨hxLo,hxHi⟩ ⟨hyLo,half⟩
  · exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_9_r1 x y ⟨hxLo,hxHi⟩ ⟨half,hyHi⟩

#print axioms solution

-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_9_r0
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:06:02.105555+00:00
-- url     : https://prove2.me/submissions/7eca395b-7fb5-4f42-9419-dd3878449776

import Theorems.hex_a7.hex_f2.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_9
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators
theorem solution :
    ∀ x y : ℝ, (((-1:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) → (((-1:ℚ):ℝ)≤y ∧ y≤((0:ℚ):ℝ)) →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(11/25:ℚ), (327/800:ℚ), (97/800:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (327/800:ℚ), (113/800:ℚ), (1/100:ℚ)], ![(11/25:ℚ), (11/25:ℚ), (9/100:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (11/25:ℚ), (11/100:ℚ), (1/100:ℚ)], ![(283/640:ℚ), (283/640:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(1447/3200:ℚ), (1447/3200:ℚ), (137/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (327/800:ℚ), (73/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (327/800:ℚ), (89/800:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (663/1600:ℚ), (137/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (139/320:ℚ), (137/1600:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(74737149/500000000:ℚ), (418012557/1000000000:ℚ), (86502629/200000000:ℚ)], ![(150701029/1000000000:ℚ), (411009867/1000000000:ℚ), (27393069/62500000:ℚ)], ![(118865317/1000000000:ℚ), (13826541/31250000:ℚ), (438685371/1000000000:ℚ)], ![(119470577/1000000000:ℚ), (219666369/500000000:ℚ), (88239337/200000000:ℚ)], ![(57130789/500000000:ℚ), (444090007/1000000000:ℚ), (88329683/200000000:ℚ)], ![(23812857/250000000:ℚ), (225987773/500000000:ℚ), (226386513/500000000:ℚ)], ![(3008929/25000000:ℚ), (423858703/1000000000:ℚ), (455784137/1000000000:ℚ)], ![(24105607/200000000:ℚ), (207344693/500000000:ℚ), (464782579/1000000000:ℚ)], ![(114925269/1000000000:ℚ), (213825999/500000000:ℚ), (457422733/1000000000:ℚ)], ![(23812857/250000000:ℚ), (87508699/200000000:ℚ), (467205077/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨hxl, hxu⟩ := hx
  obtain ⟨hyl, hyu⟩ := hy
  norm_num at hxl hxu hyl hyu
  exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_9 x y (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)

-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_0_r00
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:07:07.760505+00:00
-- url     : https://prove2.me/submissions/63143ad5-2fec-4bba-a358-4572f8a8ec0e

import Theorems.hex_45.hex_9f.Thm_HlawkaSchatten_LpThreshold_critical_budget_thin_weight_interior_strip_ray95_group_0
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators
theorem solution :
    ∀ x y : ℝ, (((-1:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) → (((-1:ℚ):ℝ)≤y ∧ y≤((0:ℚ):ℝ)) →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (69/1600:ℚ), (27/1600:ℚ)], ![(303/640:ℚ), (303/640:ℚ), (69/1600:ℚ), (1/100:ℚ)], ![(773/1600:ℚ), (71/160:ℚ), (69/1600:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (29/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (69/1600:ℚ), (37/1600:ℚ)], ![(49/100:ℚ), (9/20:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (49/100:ℚ), (1/100:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(36513321/500000000:ℚ), (230244219/500000000:ℚ), (11662123/25000000:ℚ)], ![(2396527/40000000:ℚ), (468791451/1000000000:ℚ), (235647687/500000000:ℚ)], ![(14979571/250000000:ℚ), (468340697/1000000000:ℚ), (471741019/1000000000:ℚ)], ![(53057907/1000000000:ℚ), (117912803/250000000:ℚ), (475290881/1000000000:ℚ)], ![(18271309/250000000:ℚ), (57558113/125000000:ℚ), (23322493/50000000:ℚ)], ![(33076793/500000000:ℚ), (116590201/250000000:ℚ), (46748561/100000000:ℚ)], ![(13230907/200000000:ℚ), (461680859/1000000000:ℚ), (236082303/500000000:ℚ)], ![(29972379/500000000:ℚ), (234841369/500000000:ℚ), (58796563/125000000:ℚ)], ![(26527117/500000000:ℚ), (18591521/40000000:ℚ), (482157741/1000000000:ℚ)], ![(19989949/1000000000:ℚ), (489867571/1000000000:ℚ), (6126781/12500000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨hxl, hxu⟩ := hx
  obtain ⟨hyl, hyu⟩ := hy
  norm_num at hxl hxu hyl hyu
  exact HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_0 x y (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)

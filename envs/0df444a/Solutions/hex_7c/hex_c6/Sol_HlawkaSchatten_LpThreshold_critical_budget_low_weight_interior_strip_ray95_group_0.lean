-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:03:54.238362+00:00
-- url     : https://prove2.me/submissions/f3f83bce-2285-409d-a9c4-0255200c0087

import Theorems.hex_e1.hex_9e.Thm_HlawkaSchatten_LpThreshold_critical_budget_low_weight_interior_strip_ray95_group_0_r0
import Theorems.hex_df.hex_68.Thm_HlawkaSchatten_LpThreshold_critical_budget_low_weight_interior_strip_ray95_group_0_r1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(19/40:ℚ), (321/800:ℚ), (99/1600:ℚ), (99/1600:ℚ)], ![(19/40:ℚ), (321/800:ℚ), (3/32:ℚ), (3/100:ℚ)], ![(19/40:ℚ), (93/200:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (87/1600:ℚ), (87/1600:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (63/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (9/20:ℚ), (3/100:ℚ), (3/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(30890087/250000000:ℚ), (43793991/100000000:ℚ), (219249871/500000000:ℚ)], ![(30890087/250000000:ℚ), (419243151/1000000000:ℚ), (457196501/1000000000:ℚ)], ![(59763983/1000000000:ℚ), (94690907/200000000:ℚ), (233390741/500000000:ℚ)], ![(10827691/100000000:ℚ), (88962853/200000000:ℚ), (17876353/40000000:ℚ)], ![(4329741/40000000:ℚ), (84850791/200000000:ℚ), (11687563/25000000:ℚ)], ![(59763919/1000000000:ℚ), (473309511/1000000000:ℚ), (46692657/100000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hxLo : ((-1:ℚ):ℝ)≤x := by simpa using (abs_le.mp hx).1
  have hxHi : x≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hx).2
  have hyLo : ((-1:ℚ):ℝ)≤y := by simpa using (abs_le.mp hy).1
  have hyHi : y≤((1:ℚ):ℝ) := by simpa using (abs_le.mp hy).2
  rcases le_total x ((0:ℚ):ℝ) with half | half
  · exact HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_0_r0 x y ⟨hxLo,half⟩ ⟨hyLo,hyHi⟩
  · exact HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_0_r1 x y ⟨half,hxHi⟩ ⟨hyLo,hyHi⟩

#print axioms solution

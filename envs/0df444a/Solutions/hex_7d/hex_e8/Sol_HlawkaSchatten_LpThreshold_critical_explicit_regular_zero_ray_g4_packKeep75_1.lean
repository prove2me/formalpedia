-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g4_packKeep75_1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:33:36.360063+00:00
-- url     : https://prove2.me/submissions/fb6b6545-08ed-41f9-9f49-3066f0fc9296

import Theorems.hex_ce.hex_1d.Thm_HlawkaSchatten_LpThreshold_critical_explicit_regular_zero_ray_g4
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators
theorem solution :
    ∀ x y : ℝ,
      (((((-1/4:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1/2:ℚ):ℝ))) ∨
      ((((-1:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) ∧ (((-1:ℚ):ℝ)≤y ∧ y≤((0:ℚ):ℝ))) ∨
      ((((0:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) ∧ (((-1:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ))) ∨
      ((((-1:ℚ):ℝ)≤x ∧ x≤((-1/2:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ))) ∨
      ((((-1/2:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) ∧ (((1/2:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)))) →
      let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ), (0:ℚ)], ![(33/100:ℚ), (33/100:ℚ), (33/100:ℚ), (1/100:ℚ)], ![(11/40:ℚ), (29/80:ℚ), (29/80:ℚ), (0:ℚ)], ![(1089/4000:ℚ), (2871/8000:ℚ), (2871/8000:ℚ), (1/100:ℚ)], ![(359/1200:ℚ), (359/1200:ℚ), (241/600:ℚ), (0:ℚ)], ![(11847/40000:ℚ), (11847/40000:ℚ), (7953/20000:ℚ), (1/100:ℚ)], ![(11/40:ℚ), (97/300:ℚ), (241/600:ℚ), (0:ℚ)], ![(1089/4000:ℚ), (3201/10000:ℚ), (7953/20000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ)], ![(556501661/1677721600:ℚ), (17485341/52428800:ℚ), (561689027/1677721600:ℚ)], ![(29/80:ℚ), (29/80:ℚ), (11/40:ℚ)], ![(3021715571/8388608000:ℚ), (3041210821/8388608000:ℚ), (290710201/1048576000:ℚ)], ![(241/600:ℚ), (359/1200:ℚ), (359/1200:ℚ)], ![(16729161281/41943040000:ℚ), (1573493409/5242880000:ℚ), (12625931447/41943040000:ℚ)], ![(241/600:ℚ), (97/300:ℚ), (11/40:ℚ)], ![(16734985131/41943040000:ℚ), (6789563877/20971520000:ℚ), (2325785423/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y region
  apply HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g4 x y <;> rcases region with ⟨⟨hxl,hxu⟩,⟨hyl,hyu⟩⟩ | ⟨⟨hxl,hxu⟩,⟨hyl,hyu⟩⟩ | ⟨⟨hxl,hxu⟩,⟨hyl,hyu⟩⟩ | ⟨⟨hxl,hxu⟩,⟨hyl,hyu⟩⟩ | ⟨⟨hxl,hxu⟩,⟨hyl,hyu⟩⟩ <;> apply abs_le.mpr <;> constructor <;> norm_num at * <;> linarith

-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:49:39.603134+00:00
-- url     : https://prove2.me/submissions/ddd29d92-bc67-4d87-83bc-eaa66be802d1

import Theorems.hex_6d.hex_7e.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g5_rational400pack0
import Theorems.hex_94.hex_53.Thm_HlawkaSchatten_LpThreshold_critical_explicit_high_zero_ray_g5_rational400pack1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 12 → Fin 4 → ℚ := ![![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)], ![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)], ![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)], ![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (4/9:ℚ), (49/99:ℚ), (0:ℚ)], ![(3/50:ℚ), (11/25:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 12 → Fin 3 → ℚ := ![![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)], ![(980836051/2097152000:ℚ), (3746779099/8388608000:ℚ), (718484697/8388608000:ℚ)], ![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)], ![(3923300739/8388608000:ℚ), (3758875833/8388608000:ℚ), (176607857/2097152000:ℚ)], ![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)], ![(15946669/33554432:ℚ), (460418741/1048576000:ℚ), (359295411/4194304000:ℚ)], ![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)], ![(4043582207/8388608000:ℚ), (3759604123/8388608000:ℚ), (58542167/838860800:ℚ)], ![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)], ![(16233509/33554432:ℚ), (3690283133/8388608000:ℚ), (639947617/8388608000:ℚ)], ![(49/99:ℚ), (4/9:ℚ), (2/33:ℚ)], ![(32541689/67108864:ℚ), (747095041/1677721600:ℚ), (58542167/838860800:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 12,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  have hx0 : ((-1:ℚ):ℝ)≤x := by simpa only [Rat.cast_neg, Rat.cast_one] using (abs_le.mp hx).1
  have hx1 : x≤((1:ℚ):ℝ) := by simpa only [Rat.cast_one] using (abs_le.mp hx).2
  have hy0 : ((-1:ℚ):ℝ)≤y := by simpa only [Rat.cast_neg, Rat.cast_one] using (abs_le.mp hy).1
  have hy1 : y≤((1:ℚ):ℝ) := by simpa only [Rat.cast_one] using (abs_le.mp hy).2
  rcases le_total x ((0:ℚ):ℝ) with cut | cut
  · rcases le_total y ((0:ℚ):ℝ) with cut0 | cut0
    · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g5_rational400pack0 x y (Or.inl (⟨⟨hx0,cut⟩,⟨hy0,cut0⟩⟩))
    · rcases le_total x ((-1/2:ℚ):ℝ) with cut01 | cut01
      · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g5_rational400pack1 x y (Or.inl (⟨⟨hx0,cut01⟩,⟨cut0,hy1⟩⟩))
      · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g5_rational400pack0 x y (Or.inr (Or.inl (⟨⟨cut01,cut⟩,⟨cut0,hy1⟩⟩)))
  · rcases le_total y ((0:ℚ):ℝ) with cut1 | cut1
    · rcases le_total x ((1/2:ℚ):ℝ) with cut10 | cut10
      · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g5_rational400pack0 x y (Or.inr (Or.inr (Or.inl (⟨⟨cut,cut10⟩,⟨hy0,cut1⟩⟩))))
      · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g5_rational400pack1 x y (Or.inr (Or.inl (⟨⟨cut10,hx1⟩,⟨hy0,cut1⟩⟩)))
    · rcases le_total x ((1/2:ℚ):ℝ) with cut11 | cut11
      · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g5_rational400pack1 x y (Or.inr (Or.inr (⟨⟨cut,cut11⟩,⟨cut1,hy1⟩⟩)))
      · exact HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g5_rational400pack0 x y (Or.inr (Or.inr (Or.inr (⟨⟨cut11,hx1⟩,⟨cut1,hy1⟩⟩))))

#print axioms solution

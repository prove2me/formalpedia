-- Prove2me | solution 1 for Hlawka330.b1s0budget
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:25:30.838243+00:00
-- url     : https://prove2.me/submissions/8928eba6-1f35-48ea-9d5d-0b3140592cbd

import Theorems.hex_39.hex_19.Thm_Hlawka330_b1s0budgetc0
import Theorems.hex_b6.hex_4d.Thm_Hlawka330_b1s0budgetc1
import Theorems.hex_8b.hex_b9.Thm_Hlawka330_b1s0budgetc2
import Theorems.hex_45.hex_52.Thm_Hlawka330_b1s0budgetc3
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
open HlawkaSchatten.DiagonalConstruction

theorem solution (p : ℝ) (Y : Fin 3 → Fin 3 → ℝ) :
    ((67/20:ℚ):ℝ)≤p → p≤((17/5:ℚ):ℝ) → (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6=((41/50:ℚ):ℝ) →
    (((-29/50:ℚ):ℝ)≤(Y 0 0+Y 1 1+Y 2 2)/3 ∧ (Y 0 0+Y 1 1+Y 2 2)/3≤((-21/40:ℚ):ℝ)) →
    ((7/1000:ℚ):ℝ)≤tripleDeficit p (cyclicConstant p) (fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6) := by
  intro hp0 hp1 hm hd
  by_cases hx0 : p≤((269/80:ℚ):ℝ)
  · exact Hlawka330.b1s0budgetc0 p Y hp0 hx0 hm hd
  by_cases hx1 : p≤((27/8:ℚ):ℝ)
  · exact Hlawka330.b1s0budgetc1 p Y (le_of_not_ge hx0) hx1 hm hd
  by_cases hx2 : p≤((271/80:ℚ):ℝ)
  · exact Hlawka330.b1s0budgetc2 p Y (le_of_not_ge hx1) hx2 hm hd
  exact Hlawka330.b1s0budgetc3 p Y (le_of_not_ge hx2) hp1 hm hd

#print axioms solution

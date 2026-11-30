-- Prove2me | solution 1 for Hlawka330.b0s1budget
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:09:43.286034+00:00
-- url     : https://prove2.me/submissions/4edf6c51-b2b3-41c4-ba06-c2316f89a680

import Theorems.hex_31.hex_a0.Thm_Hlawka330_b0s1budgetc0
import Theorems.hex_f2.hex_53.Thm_Hlawka330_b0s1budgetc1
import Theorems.hex_53.hex_91.Thm_Hlawka330_b0s1budgetc2
import Theorems.hex_67.hex_9c.Thm_Hlawka330_b0s1budgetc3
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
open HlawkaSchatten.DiagonalConstruction

theorem solution (p : ℝ) (Y : Fin 3 → Fin 3 → ℝ) :
    ((33/10:ℚ):ℝ)≤p → p≤((67/20:ℚ):ℝ) → (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6=((41/50:ℚ):ℝ) →
    (((-123/200:ℚ):ℝ)≤(Y 0 0+Y 1 1+Y 2 2)/3 ∧ (Y 0 0+Y 1 1+Y 2 2)/3≤((-29/50:ℚ):ℝ)) →
    ((3/2500:ℚ):ℝ)≤tripleDeficit p (cyclicConstant p) (fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6) := by
  intro hp0 hp1 hm hd
  by_cases hx0 : p≤((53/16:ℚ):ℝ)
  · exact Hlawka330.b0s1budgetc0 p Y hp0 hx0 hm hd
  by_cases hx1 : p≤((133/40:ℚ):ℝ)
  · exact Hlawka330.b0s1budgetc1 p Y (le_of_not_ge hx0) hx1 hm hd
  by_cases hx2 : p≤((267/80:ℚ):ℝ)
  · exact Hlawka330.b0s1budgetc2 p Y (le_of_not_ge hx1) hx2 hm hd
  exact Hlawka330.b0s1budgetc3 p Y (le_of_not_ge hx2) hp1 hm hd

#print axioms solution

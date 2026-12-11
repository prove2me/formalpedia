-- Prove2me | solution 1 for SpecialFunctionMonotonicity.recip_linear_tangent_list
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:02:38.95968+00:00
-- url     : https://prove2.me/submissions/9a86e07f-1791-415d-85ef-977993edfe5f

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem solution (D uBar : Int) (pts : List (Int × Int)) :
    let R := recipSum D pts
    let V := varDeficitSum D uBar pts
    (R.1 * (D + uBar) ^ 2 - (sumP pts * D * (D + uBar) + D * (sumP pts * uBar - sumPU pts)) * R.2) * V.2
      = V.1 * ((D + uBar) ^ 2 * R.2) := by
  induction pts with
  | nil => simp [recipSum, varDeficitSum, sumP, sumPU]
  | cons hd tl ih =>
    dsimp only at ih ⊢
    simp only [recipSum, varDeficitSum, addFrac, sumP, sumPU]
    -- Algebraic single-term identity:
    -- p*D/(D+u) - p*D/(D+uBar) - p*D*(uBar - u)/(D+uBar)^2 = p*D*(u - uBar)^2 / ((D+uBar)^2*(D+u))
    grind

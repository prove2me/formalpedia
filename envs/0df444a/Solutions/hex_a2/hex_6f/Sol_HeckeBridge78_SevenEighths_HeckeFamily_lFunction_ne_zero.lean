-- Prove2me | solution 1 for HeckeBridge78.SevenEighths.HeckeFamily.lFunction_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:17:13.539503+00:00
-- url     : https://prove2.me/submissions/7e493e08-0bc4-4f45-bd5a-0a336d9bbd0a

import Definitions.hex_2d.hex_47.Def_HeckeSevenEighths
import Definitions.hex_e4.hex_0a.Def_HeckeBridge78
import Theorems.hex_8d.hex_f7.Thm_OAI_SevenEighths_HeckeFamily_LFunction_ne_zero_of_seven_eighths_lt_re

namespace HeckeBridge78Transfer

/-- A character of the bridge copy, as a character of the published bundle `Def_HeckeSevenEighths`. -/
def toOAI (χ : HeckeBridge78.SevenEighths.HeckeFamily.Character) :
    OAI.SevenEighths.HeckeFamily.Character where
  modulus := χ.modulus
  modulus_ne_bot := χ.modulus_ne_bot
  residue := χ.residue
  unit_trivial := χ.unit_trivial
  period := χ.period
  period_pos := χ.period_pos
  period_mem := χ.period_mem

theorem lFunction_eq (χ : HeckeBridge78.SevenEighths.HeckeFamily.Character) (s : ℂ) :
    HeckeBridge78.SevenEighths.HeckeFamily.LFunction χ s =
      OAI.SevenEighths.HeckeFamily.LFunction (toOAI χ) s := rfl

end HeckeBridge78Transfer

theorem solution (χ : HeckeBridge78.SevenEighths.HeckeFamily.Character) {s : ℂ}
    (hs : (7 / 8 : ℝ) < s.re) (hpole : ¬ (χ.residue = 1 ∧ s = 1)) :
    HeckeBridge78.SevenEighths.HeckeFamily.LFunction χ s ≠ 0 := by
  rw [HeckeBridge78Transfer.lFunction_eq]
  exact OAI.SevenEighths.HeckeFamily.LFunction_ne_zero_of_seven_eighths_lt_re _ hs hpole

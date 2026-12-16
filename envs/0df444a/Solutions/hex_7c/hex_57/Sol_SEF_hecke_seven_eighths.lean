-- Prove2me | solution 1 for SEF.hecke_seven_eighths
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:21:42.062486+00:00
-- url     : https://prove2.me/submissions/398e6a06-9a90-4c54-87eb-bea571235a49

import Definitions.hex_4b.hex_a5.Def_SEF_hecke
import Theorems.hex_a2.hex_6f.Thm_HeckeBridge78_SevenEighths_HeckeFamily_lFunction_ne_zero

namespace SEFFromBridge

/-- A character of LG's bundle `Def_SEF_hecke`, as a character of the bridge copy. -/
def toBridge (χ : OAI.SevenEighths.HeckeFamily.Character) :
    HeckeBridge78.SevenEighths.HeckeFamily.Character where
  modulus := χ.modulus
  modulus_ne_bot := χ.modulus_ne_bot
  residue := χ.residue
  unit_trivial := χ.unit_trivial
  period := χ.period
  period_pos := χ.period_pos
  period_mem := χ.period_mem

theorem lFunction_eq (χ : OAI.SevenEighths.HeckeFamily.Character) (s : ℂ) :
    OAI.SevenEighths.HeckeFamily.LFunction χ s =
      HeckeBridge78.SevenEighths.HeckeFamily.LFunction (toBridge χ) s := rfl

end SEFFromBridge

theorem solution
    (χ : OAI.SevenEighths.HeckeFamily.Character) {s : ℂ} (hs : (7 / 8 : ℝ) < s.re)
    (hpole : ¬ (χ.residue = 1 ∧ s = 1)) :
    OAI.SevenEighths.HeckeFamily.LFunction χ s ≠ 0 := by
  rw [SEFFromBridge.lFunction_eq]
  exact HeckeBridge78.SevenEighths.HeckeFamily.lFunction_ne_zero (SEFFromBridge.toBridge χ) hs hpole

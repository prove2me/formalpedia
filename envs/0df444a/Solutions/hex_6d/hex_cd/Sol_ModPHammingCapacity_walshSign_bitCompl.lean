-- Prove2me | solution 1 for ModPHammingCapacity.walshSign_bitCompl
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:18:58.912874+00:00
-- url     : https://prove2.me/submissions/f1f33874-f1b9-49f1-a8b6-a1d8726029c6

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
import Theorems.hex_a3.hex_75.Thm_ModPHammingCapacity_dotCountVec_compl_add

open ModPHammingCapacity

theorem solution {n : Nat} (u x : Fin n → Bool) :
    walshSign u (bitComplVec x) = (if hamWeightVec u % 2 = 0 then (1 : Int) else -1) * walshSign u x := by
  have hsum := dotCountVec_compl_add u x
  simp only [walshSign]
  by_cases hw : hamWeightVec u % 2 = 0
  · by_cases hd : dotCountVec u x % 2 = 0
    · have hc : dotCountVec u (bitComplVec x) % 2 = 0 := by omega
      simp [hw, hd, hc]
    · have hc : dotCountVec u (bitComplVec x) % 2 ≠ 0 := by omega
      simp [hw, hd, hc]
  · by_cases hd : dotCountVec u x % 2 = 0
    · have hc : dotCountVec u (bitComplVec x) % 2 ≠ 0 := by omega
      simp [hw, hd, hc]
    · have hc : dotCountVec u (bitComplVec x) % 2 = 0 := by omega
      simp [hw, hd, hc]

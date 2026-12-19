-- Prove2me | solution 1 for AirrW2AperiodicEnergy.autocorr_zero_eq_len_sign
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:21:38.68973+00:00
-- url     : https://prove2.me/submissions/8e3a0b56-f23c-44ce-8ba9-07cf40594ab3

import Definitions.hex_82.hex_79.Def_AirrW2AperiodicEnergy

open AirrW2AperiodicEnergy

theorem solution {n : Nat} (w : Fin n → Int) (hw : IsSignWord w) :
    autocorr w 0 = (n : Int) := by
  unfold autocorr sumAll
  apply sumPrefix_const_one
  intro i
  have hlt : i.val + 0 < n := by omega
  simp only [hlt, ↓reduceDIte]
  rcases hw i with h | h <;> simp [h]

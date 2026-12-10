-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.windowSum_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:44:52.153021+00:00
-- url     : https://prove2.me/submissions/b04d7f54-78a2-45df-b6a0-6e6f63972fb7

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem solution (p : Nat → Int) (t W : Nat) (c : Int)
    (hc : ∀ i, t ≤ i → i < t + W → p i = c) :
    windowSum p t W = (W : Int) * c := by
  have haux : ∀ m, m ≤ W → windowSum p t m = (m : Int) * c := by
    intro m hm
    induction m with
    | zero => simp [windowSum]
    | succ m ih =>
      simp only [windowSum]
      rw [ih (by omega), hc (t + m) (by omega) (by omega)]
      have hcast : ((m + 1 : Nat) : Int) * c = (m : Int) * c + c := by grind
      omega
  exact haux W (Nat.le_refl W)

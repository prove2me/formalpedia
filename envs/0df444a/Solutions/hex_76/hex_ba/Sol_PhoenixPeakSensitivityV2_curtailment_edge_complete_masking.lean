-- Prove2me | solution 1 for PhoenixPeakSensitivityV2.curtailment_edge_complete_masking
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:48:04.514192+00:00
-- url     : https://prove2.me/submissions/16415ba8-6cd6-4924-952f-dc0f1db84812

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP
import Theorems.hex_50.hex_dc.Thm_PhoenixPeakSensitivityV2_windowSum_const

open PhoenixPeakSensitivityV2

theorem solution (p : Nat → Int) (pBase deltaP : Int)
    (t0 W : Nat)
    (hpre : ∀ i, t0 ≤ i → i < t0 + W → p i = pBase)
    (hcurt : ∀ i, t0 + W ≤ i → i < t0 + 2 * W → p i = pBase - deltaP) :
    windowSum p t0 W - windowSum p (t0 + W) W = (W : Int) * deltaP := by
  have hA := windowSum_const p t0 W pBase hpre
  have hB := windowSum_const p (t0 + W) W (pBase - deltaP) (fun i h1 h2 => hcurt i h1 (by omega))
  rw [hA, hB]
  grind

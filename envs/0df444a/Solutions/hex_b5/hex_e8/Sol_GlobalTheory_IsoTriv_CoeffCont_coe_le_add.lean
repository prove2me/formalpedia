-- Prove2me | solution 1 for GlobalTheory.IsoTriv.CoeffCont.coe_le_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:26:38.852008+00:00
-- url     : https://prove2.me/submissions/c93210b8-3e44-4b1f-8fb4-8a4a9fdc8011

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_5a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeriesCoeffUniformlyContinuousInCoeffsProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsoTriv GlobalTheory.IsoTriv.CoeffCont
open MvPowerSeries
namespace GlobalTheory.IsoTriv.CoeffCont
theorem _root_.solution {a b : WithTop ℝ} {x y : ℝ} (ha : (x : WithTop ℝ) ≤ a) (hb : (y : WithTop ℝ) ≤ b) :
    ((x + y : ℝ) : WithTop ℝ) ≤ a + b := by
  rw [WithTop.coe_add]; exact add_le_add ha hb
end GlobalTheory.IsoTriv.CoeffCont

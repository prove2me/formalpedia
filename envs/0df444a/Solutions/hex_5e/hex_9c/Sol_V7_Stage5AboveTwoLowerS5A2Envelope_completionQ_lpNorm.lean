-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.completionQ_lpNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:05:23.705216+00:00
-- url     : https://prove2.me/submissions/7c57a869-cb4f-414c-b90b-7ae3836439ec

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
import Theorems.hex_0b.hex_0e.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completionQ_lpPower

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution
    (data₁ data₂ : LowerCompletionData p d T)
    (hdistinct₁ : ∀ t < T, ∀ s < t, data₁.sigma s ≠ data₁.sigma t)
    (hdistinct₂ : ∀ t < T, ∀ s < t, data₂.sigma s ≠ data₂.sigma t)
    (hxi₁ : ∀ i < T, data₁.xi i = 1 ∨ data₁.xi i = -1)
    (hxi₂ : ∀ i < T, data₂.xi i = 1 ∨ data₂.xi i = -1)
    (r : ℝ) (x : Point d) :
    lpNorm r (completionQ data₁ data₂ hdistinct₁ hdistinct₂ x) = lpNorm r x := by
  unfold lpNorm O3.lpNorm
  rw [completionQ_lpPower data₁ data₂ hdistinct₁ hdistinct₂ hxi₁ hxi₂ r x]
end V7.Stage5AboveTwoLowerS5A2Envelope

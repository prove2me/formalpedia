-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.completion_partialH_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:09:49.862801+00:00
-- url     : https://prove2.me/submissions/05f70852-85dd-4967-8738-43ac3117496b

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
import Theorems.hex_5e.hex_9c.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completionQ_lpNorm
import Theorems.hex_14.hex_9d.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completion_partialG_eq

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution
    (data₁ data₂ : LowerCompletionData p d T) (hT : 1 ≤ T)
    (hdelta : data₁.delta = data₂.delta)
    (hsteps₁ : ∀ t < T,
      (∀ s < t, data₁.sigma s ≠ data₁.sigma t) ∧
      (data₁.xi t = 1 ∨ data₁.xi t = -1) ∧
      ResistingMaximumAt data₁ t ∧
      (∀ x, data₁.partialH t x =
        max (data₁.partialG t x / 2) (lpNorm p x - 3 / 2)))
    (hsteps₂ : ∀ t < T,
      (∀ s < t, data₂.sigma s ≠ data₂.sigma t) ∧
      (data₂.xi t = 1 ∨ data₂.xi t = -1) ∧
      ResistingMaximumAt data₂ t ∧
      (∀ x, data₂.partialH t x =
        max (data₂.partialG t x / 2) (lpNorm p x - 3 / 2)))
    (x : Point d) :
    data₂.partialH (T - 1)
      (completionQ data₁ data₂ (fun t ht => (hsteps₁ t ht).1)
        (fun t ht => (hsteps₂ t ht).1) x) =
      data₁.partialH (T - 1) x := by
  have hlast : T - 1 < T := by omega
  let Q := completionQ data₁ data₂ (fun t ht => (hsteps₁ t ht).1)
    (fun t ht => (hsteps₂ t ht).1)
  rw [(hsteps₂ (T - 1) hlast).2.2.2, (hsteps₁ (T - 1) hlast).2.2.2]
  rw [completion_partialG_eq data₁ data₂ hT hdelta
    (fun t ht => ⟨(hsteps₁ t ht).1, (hsteps₁ t ht).2.1,
      (hsteps₁ t ht).2.2.1⟩)
    (fun t ht => ⟨(hsteps₂ t ht).1, (hsteps₂ t ht).2.1,
      (hsteps₂ t ht).2.2.1⟩) x]
  rw [completionQ_lpNorm data₁ data₂
    (fun t ht => (hsteps₁ t ht).1) (fun t ht => (hsteps₂ t ht).1)
    (fun t ht => (hsteps₁ t ht).2.1) (fun t ht => (hsteps₂ t ht).2.1) p x]
end V7.Stage5AboveTwoLowerS5A2Envelope

-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.completionQ_signedLpSymmetry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:09:19.472646+00:00
-- url     : https://prove2.me/submissions/0ced7848-7971-4c42-b643-2b007ff8baf6

import Definitions.hex_a1.hex_20.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_BaseGradient
import Definitions.hex_e5.hex_48.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OptimizerRadius
import Theorems.hex_5e.hex_9c.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completionQ_lpNorm
import Theorems.hex_8a.hex_af.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_completionQ_pairing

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
    (hxi₂ : ∀ i < T, data₂.xi i = 1 ∨ data₂.xi i = -1) :
    SignedLpSymmetry p
      (completionQ data₁ data₂ hdistinct₁ hdistinct₂)
      (completionQ data₁ data₂ hdistinct₁ hdistinct₂) := by
  refine ⟨?_, ?_, ?_⟩
  · exact fun x => completionQ_lpNorm data₁ data₂ hdistinct₁ hdistinct₂
      hxi₁ hxi₂ p x
  · exact fun s => completionQ_lpNorm data₁ data₂ hdistinct₁ hdistinct₂
      hxi₁ hxi₂ (conjugateExponent p) s
  · exact fun s x => completionQ_pairing data₁ data₂ hdistinct₁ hdistinct₂
      hxi₁ hxi₂ s x
end V7.Stage5AboveTwoLowerS5A2Envelope

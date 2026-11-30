-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.sgn_erase_of_not_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:32:29.967574+00:00
-- url     : https://prove2.me/submissions/d6f091c9-6b22-48a9-ae5d-4220ea8af30d

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic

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
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem _root_.solution {m : ℕ} {i j : Fin m} {S : Finset (Fin m)} (hij : ¬ i < j) :
    sgn j (S.erase i) = sgn j S := by
  unfold sgn
  have e : (S.erase i).filter (· < j) = S.filter (· < j) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨fun e => hij (e ▸ h'), h⟩, h'⟩
  rw [e]
end GlobalTheory.TorsionForm.FlatAcyc

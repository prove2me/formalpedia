-- Prove2me | solution 1 for GlobalTheory.FamilyFourier.ch_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:44:28.21578+00:00
-- url     : https://prove2.me/submissions/2234e167-c1c7-4af7-9dfb-e0598bbdd5db

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real
noncomputable section
open GlobalTheory GlobalTheory.FamilyFourier
namespace GlobalTheory.FamilyFourier
theorem _root_.solution {g : ℕ} (n : Fin g → ℤ) (z w : Fin g → ℂ) : ch n (z + w) = ch n z * ch n w := by
  simp only [ch, Pi.add_apply, mul_add, Finset.sum_add_distrib, ← Complex.exp_add]
end GlobalTheory.FamilyFourier

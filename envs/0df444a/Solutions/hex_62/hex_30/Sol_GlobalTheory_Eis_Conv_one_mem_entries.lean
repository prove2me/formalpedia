-- Prove2me | solution 1 for GlobalTheory.Eis.Conv.one_mem_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:15:25.783114+00:00
-- url     : https://prove2.me/submissions/76a8fca1-5589-4acc-b2f8-fd04d53b988b

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {E A : Type} [Field E] [CommRing A] [Nontrivial A] (j : E →+* A) {n ι : Type} [Fintype n] [DecidableEq n]
  [Fintype ι] [DecidableEq ι] (e : n ⊕ n ≃ ι)
namespace GlobalTheory.Eis.Conv
theorem _root_.solution (R : Subring A) (i k : n) : (1 : Matrix n n A) i k ∈ R := by
  rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
end GlobalTheory.Eis.Conv

-- Prove2me | solution 1 for GlobalTheory.Eis.Conv.cti_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:20:38.959569+00:00
-- url     : https://prove2.me/submissions/0f645c66-4dc3-40c1-8c64-5de9827730a7

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
import Theorems.hex_fa.hex_77.Thm_GlobalTheory_Eis_Conv_mem_rat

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
theorem _root_.solution {σ : A →+* A} (hσ : ∀ x ∈ j.range, σ x ∈ j.range) {a : GL n A} (ha : a ∈ (bc j).range) :
    cti σ a ∈ (bc j).range := (mem_rat j).2 fun x y => hσ _ ((mem_rat j).1 (inv_mem ha) y x)
end GlobalTheory.Eis.Conv

-- Prove2me | solution 1 for GlobalTheory.Eis.Conv.uni_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:20:59.419153+00:00
-- url     : https://prove2.me/submissions/a936bdb5-b9f2-488d-8b3d-df519926d86f

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
import Theorems.hex_fa.hex_77.Thm_GlobalTheory_Eis_Conv_mem_rat
import Theorems.hex_d7.hex_f8.Thm_GlobalTheory_Eis_Conv_blocks_mem
import Theorems.hex_62.hex_30.Thm_GlobalTheory_Eis_Conv_one_mem_entries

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
theorem _root_.solution (S : Matrix n n E) : uni e (S.map j) ∈ (bc j).range :=
  (mem_rat j).2 (blocks_mem e (one_mem_entries _) (fun _ _ => ⟨_, rfl⟩) (fun _ _ => zero_mem _) (one_mem_entries _))
end GlobalTheory.Eis.Conv

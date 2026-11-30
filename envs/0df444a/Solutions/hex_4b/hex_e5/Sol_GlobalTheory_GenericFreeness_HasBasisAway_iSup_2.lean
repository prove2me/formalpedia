-- Prove2me | solution 2 for GlobalTheory.GenericFreeness.HasBasisAway.iSup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:37:09.797235+00:00
-- url     : https://prove2.me/submissions/b74b7817-1848-421f-a5ab-f076916bf78e

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_e0.hex_3f.Thm_GlobalTheory_GenericFreeness_isBasisAway_empty
import Theorems.hex_7d.hex_08.Thm_GlobalTheory_GenericFreeness_IsBasisAway_union
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GlobalTheory.GenericFreeness
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {X : Type*} [AddCommGroup X] [Module R X]
namespace GlobalTheory.GenericFreeness
namespace HasBasisAway
theorem _root_.solution {a : R} (F : ℕ → Submodule R M) (hF : Monotone F)
    (h : ∀ d, HasBasisAway a (F d) (F (d + 1))) : HasBasisAway a (F 0) (⨆ d, F d) := by
  choose s hs using h
  let t : ℕ → Set M := fun d => Nat.rec ∅ (fun d t => t ∪ s d) d
  have ht : ∀ d, IsBasisAway a (F 0) (F d) (t d) := by
    intro d
    induction d with
    | zero => exact isBasisAway_empty a _
    | succ d ih => exact ih.union (hF (Nat.zero_le d)) (hF (Nat.le_succ d)) (hs d)
  have hmono : Monotone t := monotone_nat_of_le_succ fun d => Set.subset_union_left
  refine ⟨⋃ d, t d, Set.iUnion_subset fun d => (ht d).1.trans (le_iSup F d), ?_, fun m hm => ?_⟩
  · exact linearIndepOn_iUnion_of_directed hmono.directed_le fun d => (ht d).2.1
  · obtain ⟨d, hd⟩ := (mem_iSup_of_directed F hF.directed_le).1 hm
    obtain ⟨n, hn⟩ := (ht d).2.2 m hd
    exact ⟨n, (sup_le_sup_left (span_mono (Set.subset_iUnion t d)) (F 0) :) hn⟩
end HasBasisAway
end GlobalTheory.GenericFreeness

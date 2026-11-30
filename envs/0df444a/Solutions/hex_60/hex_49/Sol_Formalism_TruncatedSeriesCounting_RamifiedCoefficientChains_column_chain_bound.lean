-- Prove2me | solution 1 for Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.column_chain_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:35:54.794589+00:00
-- url     : https://prove2.me/submissions/1b1e3bed-6eca-42f4-89d1-64ee29a896e6

import Definitions.hex_c5.hex_bb.Def_Formalism_TruncatedSeriesCounting_RamifiedValuationInequality
import Definitions.hex_bb.hex_2c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_ColChain
import Theorems.hex_7c.hex_95.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_chain_len_add
import Theorems.hex_d1.hex_16.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_chain_len_le_of_le_sup
import Theorems.hex_5b.hex_96.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_chain_len_le_top
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains
section Chain
variable {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]
end Chain
private lemma comap_subtype_inf_of_le {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]
    (A B C : Submodule O M) (h : A ≤ C) : (B ⊓ C).comap A.subtype = B.comap A.subtype := by
  ext x
  simp [h x.2]
end Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains
namespace Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains
theorem _root_.solution : ColChain := by
  unfold ColChain
  intro O _ M _ _ P k F h0 hF
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    exact chain_len_le_top (F 0) P (by rw [h0]; exact le_sup_left)
  | succ k ih =>
    have hk : F (k + 1) ≤ F k := hF k (Nat.lt_succ_self k)
    have ih' := ih (fun i hi => hF i (Nat.lt_succ_of_lt hi))
    have e1 := chain_len_add (P ⊓ F k) ((F (k + 1) ⊔ P) ⊓ F k) (F k)
      (inf_le_inf_right _ le_sup_right) inf_le_right
    rw [comap_subtype_inf_of_le (F k) P (F k) le_rfl, comap_subtype_inf_of_le (F k) (F (k + 1) ⊔ P) (F k) le_rfl] at e1
    have e2 := chain_len_le_of_le_sup (F (k + 1)) (P ⊓ F k) ((F (k + 1) ⊔ P) ⊓ F k)
      (le_inf le_sup_left hk) (le_of_eq (sup_inf_assoc_of_le P hk))
    rw [comap_subtype_inf_of_le (F (k + 1)) P (F k) hk] at e2
    rw [Finset.sum_range_succ, add_assoc]
    refine le_trans ih' (add_le_add le_rfl ?_)
    rw [e1, add_comm]
    exact add_le_add le_rfl e2
end Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains

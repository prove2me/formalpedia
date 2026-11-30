-- Prove2me | solution 1 for Nikodym.LowerBound.hilbert_eq_sum_layerCard
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:02:07.103918+00:00
-- url     : https://prove2.me/submissions/aab798ef-6429-4506-ac6c-802280f8f8f8

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Theorems.hex_60.hex_ad.Thm_Nikodym_LowerBound_mem_standardLE
import Theorems.hex_b0.hex_5c.Thm_Nikodym_LowerBound_hilbert_eq_card_standardLE
import Theorems.hex_7d.hex_af.Thm_Nikodym_LowerBound_mem_standardSet
import Theorems.hex_dc.hex_43.Thm_Nikodym_LowerBound_mem_layer

section
namespace Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}
private lemma card_filter_standardLE_degree (I : Ideal (MvPolynomial (Fin d) K)) {t s : ℕ}
    (hs : s ≤ t) :
    ((standardLE I t).filter fun α ↦ α.degree = s).card = layerCard (standardSet I) s := by
  classical
  rw [layerCard]
  refine Finset.card_equiv Finsupp.equivFunOnFinite fun α ↦ ?_
  rw [Finset.mem_filter, mem_standardLE, mem_layer, mem_standardSet, Equiv.symm_apply_apply,
    Finsupp.degree_eq_sum]
  simp only [Finsupp.equivFunOnFinite_apply]
  constructor
  · rintro ⟨⟨hα, -⟩, hαs⟩
    exact ⟨hαs, hα⟩
  · rintro ⟨hαs, hα⟩
    exact ⟨⟨hα, hαs ▸ hs⟩, hαs⟩
end Nikodym.LowerBound
end

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) (t : ℕ) :
    hilbert I t = ∑ s ∈ range (t + 1), layerCard (standardSet I) s := by
  classical
  rw [hilbert_eq_card_standardLE,
    card_eq_sum_card_fiberwise (f := fun α : Fin d →₀ ℕ ↦ α.degree) (t := range (t + 1))
      fun α hα ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_standardLE.mp hα).2)]
  exact Finset.sum_congr rfl fun s hs ↦
    card_filter_standardLE_degree I (Nat.lt_succ_iff.mp (mem_range.mp hs))
end Nikodym.LowerBound

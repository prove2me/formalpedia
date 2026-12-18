-- Prove2me | solution 1 for MixedPB.proposition_4_ejr_plus_k_implies_ejr_k
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:46:31.139106+00:00
-- url     : https://prove2.me/submissions/8df36fe5-3fa2-42df-a0f5-bb73b353abe1

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

open MixedPB in
theorem solution
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (Pstar : Finset P) (k : ℕ) (hk : 0 < k) :
    EJRPlusK I 1 k Pstar → EJRk I 1 k Pstar := by
  intro h N' T hcoh
  by_cases hc : (T.card : ℤ) - k < ((T ∩ Pstar).card : ℤ)
  · exact Or.inl hc
  · right
    push_neg at hc
    have hsd : k ≤ (T \ Pstar).card := by
      have := Finset.card_sdiff_add_card_inter T Pstar
      omega
    obtain ⟨Q, hQ, hQc⟩ := Finset.exists_subset_card_eq hsd
    have hQ' : Q ⊆ commonApproved I N' \ Pstar := fun x hx => by
      have := hQ hx
      rw [Finset.mem_sdiff] at this ⊢
      exact ⟨hcoh.2.1 this.1, this.2⟩
    obtain ⟨i, hi, hlt⟩ := h N' hcoh.1 Q hQ' hQc
    refine ⟨i, hi, Q, ?_, hQc.le, ?_⟩
    · intro x hx
      have := hQ' hx
      rw [Finset.mem_sdiff] at this ⊢
      exact ⟨(Finset.mem_filter.1 this.1).2 i hi, this.2⟩
    · have := hcoh.2.2
      linarith

-- Prove2me | solution 1 for MixedPB.equal_split_ejr_k_violation_needs_k_plus_one_unselected
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:13:29.819094+00:00
-- url     : https://prove2.me/submissions/295a4ef1-d044-4c60-b9c6-e4b29bcda954

import Theorems.hex_77.hex_aa.Thm_MixedPB_equal_split_unselected_part_guarantee

set_option autoImplicit false

open MixedPB in
theorem solution
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (k : ℕ) (hk : 1 ≤ k)
    (N' : Finset (Fin n)) (T : Finset P) (hcoh : IsCohesive I αE N' T)
    (hTk : (T \ Pstar).card ≤ k) :
    ((T.card : ℤ) - k < ((T ∩ Pstar).card : ℤ)) ∨
      ∃ i ∈ N', ∃ Q : Finset P,
        Q ⊆ I.approvals i \ Pstar ∧ Q.card ≤ k ∧
          costSet I T < costSatisfaction I i Pstar + costSet I Q := by
  rcases (T \ Pstar).eq_empty_or_nonempty with h0 | hne
  · left
    have hsub : T ⊆ Pstar := Finset.sdiff_eq_empty_iff_subset.1 h0
    rw [Finset.inter_eq_left.2 hsub]
    have : (1 : ℤ) ≤ k := by exact_mod_cast hk
    linarith
  · right
    obtain ⟨i, hi, hlt⟩ := equal_split_unselected_part_guarantee I pre Pstar α αE π b hequal
      hprofile hmin hmes N' T hcoh hne
    refine ⟨i, hi, T \ Pstar, ?_, hTk, hlt⟩
    intro q hq
    rw [Finset.mem_sdiff] at hq ⊢
    refine ⟨?_, hq.2⟩
    have hT := hcoh.2.1 hq.1
    rw [commonApproved, Finset.mem_filter] at hT
    exact hT.2 i hi

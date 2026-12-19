-- Prove2me | solution 1 for MixedPB.multiwinner_ejr_plus_implies_classical_ejr
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:39:01.645878+00:00
-- url     : https://prove2.me/submissions/0984c86f-ebb8-46f3-af0c-13261976348b

import Theorems.hex_cc.hex_c0.Thm_MixedPB_multiwinner_mes_satisfies_ejr_plus
set_option autoImplicit false
open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hI : IsMultiwinnerInstance I) :
    (∀ W : Finset P, MultiwinnerEJRPlus I 1 W →
      ∀ (N' : Finset (Fin n)) (ℓ : ℕ), 1 ≤ ℓ → (ℓ : ℝ) * n ≤ N'.card * I.budget →
        ℓ ≤ (commonApproved I N').card → ∃ i ∈ N', ℓ ≤ (I.approvals i ∩ W).card) ∧
    (∀ W : Finset P, IsCostMESOutcome I ∅ (fun _ => I.budget / n) W →
      ∀ (N' : Finset (Fin n)) (ℓ : ℕ), 1 ≤ ℓ → (ℓ : ℝ) * n ≤ N'.card * I.budget →
        ℓ ≤ (commonApproved I N').card → ∃ i ∈ N', ℓ ≤ (I.approvals i ∩ W).card) := by
  have gen : ∀ W : Finset P, MultiwinnerEJRPlus I 1 W →
      ∀ (N' : Finset (Fin n)) (ℓ : ℕ), 1 ≤ ℓ → (ℓ : ℝ) * n ≤ N'.card * I.budget →
        ℓ ≤ (commonApproved I N').card → ∃ i ∈ N', ℓ ≤ (I.approvals i ∩ W).card := by
    intro W hW N' ℓ hℓ hN hcommon
    have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
    have hNne : N'.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      rw [Finset.card_empty, Nat.cast_zero, zero_mul] at hN
      have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      nlinarith
    obtain ⟨i0, hi0⟩ := hNne
    by_cases hc : ℓ ≤ (commonApproved I N' ∩ W).card
    · refine ⟨i0, hi0, hc.trans (Finset.card_le_card ?_)⟩
      intro q hq
      rw [Finset.mem_inter] at hq ⊢
      refine ⟨?_, hq.2⟩
      have := hq.1
      simp only [commonApproved, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this i0 hi0
    · push Not at hc
      have hdiff : (commonApproved I N' \ W).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        have h2 : commonApproved I N' ⊆ commonApproved I N' ∩ W := by
          intro q hq
          rw [Finset.mem_inter]
          refine ⟨hq, ?_⟩
          by_contra hqW
          have : q ∈ commonApproved I N' \ W := Finset.mem_sdiff.mpr ⟨hq, hqW⟩
          rw [h] at this; simp at this
        have := Finset.card_le_card h2
        omega
      obtain ⟨p, hp⟩ := hdiff
      obtain ⟨i, hi, hfl⟩ := hW N' ⟨i0, hi0⟩ p hp
      refine ⟨i, hi, ?_⟩
      have hsat : costSatisfaction I i W = ((I.approvals i ∩ W).card : ℝ) := by
        unfold costSatisfaction costSet
        rw [Finset.inter_comm]
        simp [hI.1]
      have hle : (ℓ : ℝ) ≤ 1 * (N'.card : ℝ) * I.budget / n := by
        rw [one_mul, le_div_iff₀ hn]; linarith
      have hfl2 : (ℓ : ℤ) ≤ Int.floor (1 * (N'.card : ℝ) * I.budget / (n : ℝ)) :=
        Int.le_floor.mpr (by exact_mod_cast hle)
      have hfl3 : ((ℓ : ℤ) : ℝ) ≤ ((Int.floor (1 * (N'.card : ℝ) * I.budget / (n : ℝ)) : ℤ) : ℝ) := by
        exact_mod_cast hfl2
      have := hfl3.trans hfl
      rw [hsat] at this
      exact_mod_cast this
  refine ⟨gen, ?_⟩
  intro W hW
  apply gen W
  apply multiwinner_mes_satisfies_ejr_plus I hI 1 zero_le_one W
  simpa using hW

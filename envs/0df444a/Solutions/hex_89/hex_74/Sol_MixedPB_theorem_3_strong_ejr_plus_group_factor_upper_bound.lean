-- Prove2me | solution 1 for MixedPB.theorem_3_strong_ejr_plus_group_factor_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:25:25.348958+00:00
-- url     : https://prove2.me/submissions/ef3387f7-6082-47d7-97a5-bb4cfe7cf36b

import Theorems.hex_6f.hex_40.Thm_MixedPB_theorem_3_one_project_group_size_upper_bound
import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction

set_option autoImplicit false

namespace MixedPB.T3StrongMUpper

open MixedPB

theorem term_le {n : ℕ} {P : Type} [Fintype P] [DecidableEq P] (I : Instance n P)
    (N' : Finset (Fin n)) (p q : P) (hm : 0 < (N' ∩ supporters I p).card) :
    strongEJRTerm I ⟨I.cost, I.cost_pos⟩ N' p q ≤
      I.cost q / ((N' ∩ supporters I p).card : ℝ) := by
  unfold strongEJRTerm
  have hc := I.cost_pos q
  have hp := (I.cost_pos p).ne'
  have hmR : (0 : ℝ) < (N' ∩ supporters I p).card := by exact_mod_cast hm
  calc I.cost q * min (I.cost q / (((N' ∩ supporters I q).card : ℝ) * I.cost q))
        (I.cost p / (((N' ∩ supporters I p).card : ℝ) * I.cost p))
      ≤ I.cost q * (I.cost p / (((N' ∩ supporters I p).card : ℝ) * I.cost p)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
    _ = I.cost q / ((N' ∩ supporters I p).card : ℝ) := by field_simp

end MixedPB.T3StrongMUpper

open MixedPB MixedPB.T3StrongMUpper in
theorem solution (m : ℕ) (hm : 1 ≤ m) (θ : ℝ) (hθ : ((m : ℝ) + 1) / (2 * m) < θ) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b Pstar)
      (p : P) (hp : p ∉ Pstar) (N' : Finset (Fin n))
      (hne : (N' ∩ supporters I p).Nonempty) (hcard : (N' ∩ supporters I p).card ≤ m),
      ∃ i ∈ N', αE * θ * I.budget / (n : ℝ) <
        ∑ q ∈ (insert p Pstar) ∩ I.approvals i, strongEJRTerm I ⟨I.cost, I.cost_pos⟩ N' p q) := by
  intro h
  apply theorem_3_one_project_group_size_upper_bound m hm θ hθ
  intro n P _ _ I v B_G hBG pre Pstar α αE π b hgreedy hequal hprofile hmin hmes N' hne hcard q hq
  rw [Finset.mem_sdiff] at hq
  obtain ⟨hqc, hqP⟩ := hq
  have hsub : N' ∩ supporters I q = N' := by
    apply Finset.inter_eq_left.2
    intro i hi
    have := (Finset.mem_filter.1 hqc).2 i hi
    simp [supporters, this]
  have hne' : (N' ∩ supporters I q).Nonempty := by rw [hsub]; exact hne
  have hcard' : (N' ∩ supporters I q).card ≤ m := by rw [hsub]; exact hcard
  obtain ⟨i, hi, hlt⟩ := h I v B_G hBG pre Pstar α αE π b hgreedy hequal hprofile hmin hmes
    q hqP N' hne' hcard'
  refine ⟨i, hi, ?_⟩
  have hqi : q ∈ I.approvals i := (Finset.mem_filter.1 hqc).2 i hi
  have hN : 0 < N'.card := Finset.card_pos.2 hne
  have hNR : (0 : ℝ) < N'.card := by exact_mod_cast hN
  have hm0 : 0 < (N' ∩ supporters I q).card := by rw [hsub]; exact hN
  have hbound : ∑ x ∈ (insert q Pstar) ∩ I.approvals i, strongEJRTerm I ⟨I.cost, I.cost_pos⟩ N' q x ≤
      (costSatisfaction I i Pstar + I.cost q) / (N'.card : ℝ) := by
    have e : (insert q Pstar) ∩ I.approvals i = insert q (Pstar ∩ I.approvals i) := by
      rw [Finset.insert_inter_of_mem hqi]
    rw [e, Finset.sum_insert (fun h => hqP (Finset.mem_inter.1 h).1)]
    have h1 : ∑ x ∈ Pstar ∩ I.approvals i, strongEJRTerm I ⟨I.cost, I.cost_pos⟩ N' q x ≤
        ∑ x ∈ Pstar ∩ I.approvals i, I.cost x / (N'.card : ℝ) :=
      Finset.sum_le_sum fun x _ => by
        have := term_le I N' q x hm0; rw [hsub] at this; exact this
    have h2 := term_le I N' q q hm0
    rw [hsub] at h2
    rw [← Finset.sum_div] at h1
    unfold costSatisfaction costSet
    rw [add_div]
    linarith
  have key : αE * θ * I.budget / (n : ℝ) * (N'.card : ℝ) <
      costSatisfaction I i Pstar + I.cost q := by
    have := lt_of_lt_of_le hlt hbound
    rw [lt_div_iff₀ hNR] at this
    exact this
  have e2 : αE * θ * (N'.card : ℝ) * I.budget / (n : ℝ) =
      αE * θ * I.budget / (n : ℝ) * (N'.card : ℝ) := by ring
  rw [e2]; exact key

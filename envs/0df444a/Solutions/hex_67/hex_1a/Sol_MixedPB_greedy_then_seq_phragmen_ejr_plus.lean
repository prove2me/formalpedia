-- Prove2me | solution 1 for MixedPB.greedy_then_seq_phragmen_ejr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:53:37.382747+00:00
-- url     : https://prove2.me/submissions/fb04266b-6088-4ad6-a6fc-badad668ccbe

import Theorems.hex_ce.hex_f8.Thm_MixedPB_seq_phragmen_mixed_ejr_plus_for_small_groups
import Theorems.hex_dc.hex_8c.Thm_MixedPB_greedy_outcome_feasible
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
set_option autoImplicit false
open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (αG : ℝ) (hαG0 : 0 ≤ αG) (hαG1 : αG ≤ 1)
    (P₀ Q : Finset P)
    (hG : IsGreedyOutcome I v (αG * I.budget) ∅ P₀)
    (hQ : IsSeqPhragmenOutcome I I.budget (equalSplitPayment I P₀) P₀ Q) :
    EJRPlus I ((1 - αG) / (n : ℝ)) Q := by
  classical
  have hB := I.budget_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hP₀ : costSet I P₀ ≤ αG * I.budget :=
    (greedy_outcome_feasible I v _ ∅ P₀ hG (by simp [costSet]; positivity)).1
  set α := (I.budget - costSet I P₀) / I.budget with hα
  have hbud : costSet I P₀ + α * I.budget = I.budget := by
    rw [hα, div_mul_cancel₀ _ hB.ne']; ring
  have hαG' : 1 - αG ≤ α := by
    rw [hα, le_div_iff₀ hB]; linarith
  have hα0 : 0 ≤ α := le_trans (by linarith) hαG'
  -- the Equal-Split payment scheme
  set y : P → Fin n → ℝ := fun q i => if q ∈ I.approvals i then I.cost q / ((supporters I q).card : ℝ) else 0
    with hy
  have hy0 : ∀ q i, 0 ≤ y q i := by
    intro q i; simp only [hy]; split_ifs
    · exact div_nonneg (I.cost_pos q).le (Nat.cast_nonneg _)
    · exact le_rfl
  have hyA : ∀ q i, q ∉ I.approvals i → y q i = 0 := by
    intro q i h; simp only [hy, if_neg h]
  have hysum : ∀ q ∈ P₀, ∑ i, y q i = I.cost q := by
    intro q _
    have hcard : (0 : ℝ) < (supporters I q).card := by
      exact_mod_cast (I.support_nonempty q).card_pos
    simp only [hy]
    rw [← Finset.sum_filter]
    change ∑ i ∈ supporters I q, I.cost q / ((supporters I q).card : ℝ) = I.cost q
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hπ : (fun i => ∑ q ∈ P₀, y q i) = equalSplitPayment I P₀ := by
    funext i
    unfold equalSplitPayment
    simp only [hy]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  rw [← hπ, ← hbud] at hQ
  have h := (seq_phragmen_mixed_ejr_plus_for_small_groups I α hα0 P₀ Q y hy0 hyA hysum hQ 0).2
  intro N' hN' p hp
  obtain ⟨i, hi, hlt⟩ := h N' hN' p hp
  refine ⟨i, hi, lt_of_le_of_lt ?_ hlt⟩
  have hk : (0 : ℝ) ≤ N'.card := Nat.cast_nonneg _
  apply div_le_div_of_nonneg_right _ hn.le
  have h1 : (1 - αG) / (n : ℝ) ≤ α / (n : ℝ) := div_le_div_of_nonneg_right hαG' hn.le
  have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hk hB.le)
  nlinarith

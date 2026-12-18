-- Prove2me | solution 1 for MixedPB.claim_1_every_bounded_profile_is_rebalanced
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:46:31.139891+00:00
-- url     : https://prove2.me/submissions/f9da811f-5145-43d7-9fd3-21bca01c8eef

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

open MixedPB in
theorem solution
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (B_MES α αM : ℝ)
    (b : Fin n → ℝ)
    (hbudget : B_MES = costSet I P₀ + α * I.budget)
    (hBMES : B_MES ≤ I.budget)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ αM * I.budget / (n : ℝ))
    (hsum : ∑ i, b i = α * I.budget)
    (hlower : α ≤ αM) (hupper : αM ≤ B_MES / I.budget) :
    ∃ π : Fin n → ℝ,
      PaymentFeasible I P₀ π ∧ IsRebalanced I α π b ∧
      IsMinimumVoterBudgetShare I π b αM := by
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  set L := αM * I.budget / (n : ℝ) with hLdef
  refine ⟨fun i => L - b i, ⟨fun i => by linarith [(hb i).2], ?_⟩, ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hLdef]
    have : αM * I.budget ≤ B_MES := by rwa [le_div_iff₀ hB] at hupper
    field_simp
    linarith
  · refine ⟨⟨fun i => (hb i).1, hsum⟩, L, ⟨fun i => by simp, ⟨⟨0, I.n_pos⟩, by simp⟩⟩, ?_⟩
    intro b' L' hb' hL'
    have h1 : ∑ _i : Fin n, L' ≤ ∑ i : Fin n, ((L - b i) + b' i) :=
      Finset.sum_le_sum fun i _ => hL'.1 i
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hb'.2, hsum] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    nlinarith
  · refine ⟨L, ⟨fun i => by simp, ⟨⟨0, I.n_pos⟩, by simp⟩⟩, ?_⟩
    rw [hLdef]; field_simp

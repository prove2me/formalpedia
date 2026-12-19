-- Prove2me | solution 1 for MixedPB.theorem_2_without_share_hypothesis
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:53:15.313027+00:00
-- url     : https://prove2.me/submissions/82ba8f7a-931a-4462-a882-26a6c9c06d63

import Theorems.hex_e2.hex_01.Thm_MixedPB_theorem_2_value_based_ejr_plus

set_option autoImplicit false

open MixedPB in
theorem solution
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P)
    (rules : List (VotingRule n P)) (budgets : List ℝ)
    (initial final : Finset P) (R : VotingRule n P) (B_MES α αV vstar : ℝ)
    (pre mesOut : Finset P) (π b : Fin n → ℝ)
    (hmix : IsMixedExecution I rules budgets initial final)
    (hstage : HasStage I rules budgets initial final R B_MES pre mesOut)
    (hshare : AvailableShare I B_MES pre α)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hvalue : IsValueBasedPayment I I.cost B_MES pre π vstar)
    (hmin : IsMinimumVoterBudgetShare I π b αV)
    (hmes : IsCostMESOutcome I pre b mesOut) :
    EJRPlus I αV final := by
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  have hprinted : α ≤ αV := by
    obtain ⟨hα0, ⟨hπ0, _⟩, ⟨_, M, hM, hMmax⟩⟩ := hprofile
    obtain ⟨L, hL, rfl⟩ := hmin
    have hLM : L = M := by
      obtain ⟨h1, k, hk⟩ := hL; obtain ⟨h2, k', hk'⟩ := hM
      have := h1 k'; have := h2 k; linarith
    subst hLM
    -- the uniform profile is a competitor
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, I.n_pos⟩, Finset.mem_univ _⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
      (fun i => π i + α * I.budget / n) hne
    have hunif : BudgetProfile I α (fun _ => α * I.budget / n) := by
      refine ⟨fun _ => div_nonneg (mul_nonneg hα0 hB.le) hn.le, ?_⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have h1 := hMmax _ (π j + α * I.budget / n) hunif
      ⟨fun i => hj i (Finset.mem_univ i), ⟨j, rfl⟩⟩
    have h2 : α * I.budget / n ≤ L := by linarith [hπ0 j]
    rw [le_div_iff₀ hB]
    have := (div_le_iff₀ hn).1 h2
    linarith
  exact theorem_2_value_based_ejr_plus I rules budgets initial final R B_MES α αV vstar
    pre mesOut π b hmix hstage hshare hprofile hvalue hmin hprinted hmes

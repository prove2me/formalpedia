-- Prove2me | solution 1 for MixedPB.min_share_mono_of_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:53:12.606204+00:00
-- url     : https://prove2.me/submissions/e66d7587-38da-419c-9fec-d144c927f039

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α α' : ℝ) (π π' b b' : Fin n → ℝ)
    (hπ : ∀ i, π' i ≤ π i)
    (hsum : ∑ i, π i - ∑ i, π' i ≤ α' * I.budget - α * I.budget)
    (hb : IsRebalanced I α π b) (hb' : IsRebalanced I α' π' b') (αv αv' : ℝ)
    (h : IsMinimumVoterBudgetShare I π b αv) (h' : IsMinimumVoterBudgetShare I π' b' αv') :
    αv ≤ αv' := by
  obtain ⟨L, ⟨hL, i0, -⟩, rfl⟩ := h
  obtain ⟨L', ⟨-, i1, hi1⟩, rfl⟩ := h'
  obtain ⟨⟨hb0, hbsum⟩, -⟩ := hb
  obtain ⟨-, L2, ⟨hL2, -⟩, hopt⟩ := hb'
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  set sl : ℝ := α' * I.budget - α * I.budget - (∑ i, π i - ∑ i, π' i) with hsl
  have hsl0 : 0 ≤ sl := by linarith
  set c : Fin n → ℝ := fun i => b i + (π i - π' i) + sl / n with hc
  have hc0 : ∀ i, 0 ≤ c i := fun i => by
    have := hb0 i; have := hπ i; have := div_nonneg hsl0 hn.le
    simp only [hc]; linarith
  have hcsum : ∑ i, c i = α' * I.budget := by
    simp only [hc, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hbsum]
    rw [mul_div_cancel₀ _ hn.ne', hsl]; ring
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun i => π' i + c i)
    ⟨i0, Finset.mem_univ _⟩
  have hmin : IsMinimumEndowment π' c (π' j + c j) :=
    ⟨fun i => hj i (Finset.mem_univ _), j, rfl⟩
  have h1 : π' j + c j ≤ L2 := hopt c _ ⟨hc0, hcsum⟩ hmin
  have h2 : L2 ≤ L' := hi1 ▸ hL2 i1
  have h3 : L ≤ π' j + c j := by
    have := hL j; have := div_nonneg hsl0 hn.le
    simp only [hc]; linarith
  apply div_le_div_of_nonneg_right _ I.budget_pos.le
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

-- Prove2me | solution 1 for FoundationsRL.TabularRL.lemma17_bellman_residual
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-19T05:14:05.892855+00:00
-- url     : https://prove2.me/submissions/20bbe7d2-a28d-4cfe-8a39-a4b1a981f500

import Mathlib
import Definitions.hex_fc.hex_ef.Def_FoundationsRL_RLBasics_Core
import Definitions.hex_b7.hex_ef.Def_FoundationsRL_TabularRL_optQ

open FoundationsRL.RLBasics FoundationsRL.TabularRL

theorem solution {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A] {H : ℕ} (M : EpisodicMDP S A H)
    (hR : ∀ h, h < H → ∀ s a, 0 ≤ M.R h s a ∧ M.R h s a ≤ 1)
    (Phat : ℕ → S → A → S → ℝ) (hPhat_nonneg : ∀ h, h < H → ∀ s a s', 0 ≤ Phat h s a s')
    (hPhat_sum : ∀ h, h < H → ∀ s a, ∑ s' : S, Phat h s a s' = 1)
    (b b' : ℕ → S → A → ℝ)
    (hQ : ∀ h, h < H → ∀ s a, 0 ≤ optQ H M.R Phat b h s a)
    (hb' : ∀ h, h < H → ∀ s a, ∀ W : S → ℝ, (∀ s', W s' = 0 ∨ W s' = 1) →
      |∑ s' : S, Phat h s a s' * W s' - ∑ s' : S, M.P h s a s' * W s'| ≤ b' h s a) :
    ∀ h, h < H → ∀ s a,
      optQ H M.R Phat b h s a - bellmanOp M h (optQ H M.R Phat b (h + 1)) s a
        ≤ min (b h s a + b' h s a) 1 := by
  intro h hh s a
  have hunf : ∀ h s a, optQ H M.R Phat b h s a = if h < H then
      min 1 (M.R h s a + ∑ s', Phat h s a s' * (⨆ a', optQ H M.R Phat b (h + 1) s' a')
        + b h s a) else 0 := by
    intro h s a; rw [optQ]
  have hact : ∀ s' a', 0 ≤ optQ H M.R Phat b (h+1) s' a' ∧ optQ H M.R Phat b (h+1) s' a' ≤ 1 := by
    intro s' a'
    by_cases h1 : h + 1 < H
    · refine ⟨hQ (h+1) h1 s' a', ?_⟩
      rw [hunf, if_pos h1]
      exact min_le_left _ _
    · rw [hunf, if_neg h1]; norm_num
  obtain ⟨a0⟩ := ‹Nonempty A›
  have hV : ∀ s', 0 ≤ (⨆ a', optQ H M.R Phat b (h+1) s' a') ∧
      (⨆ a', optQ H M.R Phat b (h+1) s' a') ≤ 1 := by
    intro s'
    refine ⟨le_trans (hact s' a0).1 (le_ciSup (Finite.bddAbove_range _) a0),
      ciSup_le (fun a' => (hact s' a').2)⟩
  set V : S → ℝ := fun s' => ⨆ a', optQ H M.R Phat b (h+1) s' a' with hVdef
  -- indicator of the positive part of δ
  set W : S → ℝ := fun s' => if 0 < Phat h s a s' - M.P h s a s' then 1 else 0 with hW
  have hW01 : ∀ s', W s' = 0 ∨ W s' = 1 := by
    intro s'; simp only [hW]; split_ifs <;> simp
  have hbW := hb' h hh s a W hW01
  have hup : ∑ s', Phat h s a s' * V s' - ∑ s', M.P h s a s' * V s' ≤ b' h s a := by
    have h1 : ∑ s', Phat h s a s' * V s' - ∑ s', M.P h s a s' * V s' =
        ∑ s', (Phat h s a s' - M.P h s a s') * V s' := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intros; ring
    have h2 : ∑ s', Phat h s a s' * W s' - ∑ s', M.P h s a s' * W s' =
        ∑ s', (Phat h s a s' - M.P h s a s') * W s' := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intros; ring
    have h3 : ∑ s', (Phat h s a s' - M.P h s a s') * V s' ≤
        ∑ s', (Phat h s a s' - M.P h s a s') * W s' := by
      apply Finset.sum_le_sum
      intro s' _
      simp only [hW]
      by_cases hd : 0 < Phat h s a s' - M.P h s a s'
      · rw [if_pos hd]
        nlinarith [(hV s').2]
      · rw [if_neg hd]
        have : Phat h s a s' - M.P h s a s' ≤ 0 := not_lt.mp hd
        nlinarith [(hV s').1]
    rw [h1]
    rw [h2] at hbW
    exact le_trans h3 (le_trans (le_abs_self _) hbW)
  have hbell : 0 ≤ bellmanOp M h (optQ H M.R Phat b (h + 1)) s a := by
    unfold bellmanOp
    have := (hR h hh s a).1
    have h2 : 0 ≤ ∑ s', M.P h s a s' * ⨆ a', optQ H M.R Phat b (h + 1) s' a' :=
      Finset.sum_nonneg (fun s' _ => mul_nonneg (M.P_nonneg h s a s') (hV s').1)
    linarith
  rw [hunf h s a, if_pos hh]
  unfold bellmanOp
  apply le_min
  · have := min_le_right 1 (M.R h s a + ∑ s', Phat h s a s' * (⨆ a', optQ H M.R Phat b (h + 1) s' a')
        + b h s a)
    linarith
  · have h1 := min_le_left 1 (M.R h s a + ∑ s', Phat h s a s' * (⨆ a', optQ H M.R Phat b (h + 1) s' a')
        + b h s a)
    unfold bellmanOp at hbell
    linarith

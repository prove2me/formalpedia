-- Prove2me | solution 1 for MoneyBurningTrade.IndependentSurplus.claim_A_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T09:08:47.951643+00:00
-- url     : https://prove2.me/submissions/2d54986e-2822-458b-8356-2a404dcea879

import Mathlib
import Definitions.hex_40.hex_40.Def_MoneyBurningTrade_IndependentSurplus_NormalizedMechanism
import Definitions.hex_e6.hex_f1.Def_MoneyBurningTrade_IndependentSurplus_SeparationGrid

set_option autoImplicit false
open MoneyBurningTrade.IndependentSurplus

theorem solution (G : Grid) (τ : ℝ) (hsep : IsSeparationGrid G τ) :
    ∀ s ∈ reportInterval, ∀ b ∈ reportInterval,
      sellerIndex G τ s < buyerIndex G τ b →
      1 / 2 < (normalizedMechanism G τ).x (s, b) := by
  obtain ⟨⟨hn2, hq0, hqn, hmono⟩, hn4, δ, hδ0, hδn, hτ0, hτ, hgc⟩ := hsep
  have hnR : (4 : ℝ) ≤ G.n := by exact_mod_cast hn4
  have hδ1 : δ ≤ 1 / 400 := by
    refine hδn.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  -- the set of gaps
  set gaps := {d : ℝ | ∃ i : ℕ, 1 ≤ i ∧ i ≤ G.n ∧ d = G.q i - G.q (i - 1)} with hgaps
  have hgapB : BddBelow gaps := by
    refine ⟨0, ?_⟩
    rintro d ⟨i, hi1, hin, rfl⟩
    have := hmono (i - 1) i (by omega) hin
    linarith
  have hmg : ∀ j, 1 ≤ j → j ≤ G.n → minGap G ≤ G.q j - G.q (j - 1) := by
    intro j hj1 hjn
    exact csInf_le hgapB ⟨j, hj1, hjn, rfl⟩
  -- each ratio is at most 5δ
  set S := {v : ℝ | ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ G.n ∧
    v = (G.q (j - 1) - G.q i + 2 * τ) /
      (G.q j - G.q (i - 1) - (if 1 < i then τ else 0) -
        (if j < G.n then τ else 0))} with hS
  have hSle : ∀ v ∈ S, v ≤ 5 * δ := by
    rintro v ⟨i, j, hi, hij, hj, rfl⟩
    have hc := hgc i j hi hij hj
    have hm := hmg j (by omega) hj
    have hm2 : G.q (i - 1) < G.q (j - 1) := hmono _ _ (by omega) (by omega)
    set D := G.q j - G.q (i - 1)
    have hD : minGap G ≤ D := by simp only [D]; linarith
    have hτD : τ ≤ δ * D / 100 := hτ.trans (by gcongr)
    have hDpos : 0 < D := by
      have : 0 < minGap G := by
        have : 0 < δ * minGap G / 100 := lt_of_lt_of_le hτ0 hτ
        by_contra h; push_neg at h
        have : δ * minGap G ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ0.le h
        linarith
      linarith
    have hden : D - 2 * τ ≤ G.q j - G.q (i - 1) - (if 1 < i then τ else 0) -
        (if j < G.n then τ else 0) := by
      simp only [D]; split_ifs <;> linarith
    have hdpos : 0 < D - 2 * τ := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    have : G.q (j - 1) - G.q i + 2 * τ ≤ 5 * δ * (D - 2 * τ) := by
      simp only [D] at hc ⊢
      nlinarith [mul_nonneg hδ0.le hτ0.le]
    nlinarith
  have hne : ((2 * τ) / (G.q 2 - G.q 0 - 0 - τ)) ∈ S := by
    refine ⟨1, 2, le_rfl, by norm_num, by omega, ?_⟩
    simp only [show ¬ (1 < 1) from lt_irrefl 1, if_false, show 2 < G.n by omega, if_true]
    norm_num
  have hSbdd : BddAbove S := ⟨5 * δ, hSle⟩
  have hpos0 : 0 ≤ (2 * τ) / (G.q 2 - G.q 0 - 0 - τ) := by
    apply div_nonneg (by linarith)
    have h1 := hmg 1 le_rfl (by omega)
    have h2 := hmono 1 2 (by norm_num) (by omega)
    have : τ ≤ δ * minGap G / 100 := hτ
    have h0 := hmono 0 1 (by norm_num) (by omega)
    have hmg0 : minGap G ≤ G.q 1 - G.q 0 := h1
    nlinarith
  have hsup0 : 0 ≤ sSup S := hpos0.trans (le_csSup hSbdd hne)
  have hsup5 : sSup S ≤ 5 * δ := csSup_le ⟨_, hne⟩ hSle
  have hg1 : 1 ≤ growthFactor G τ := by
    unfold growthFactor; rw [← hS]; linarith
  have hg5 : growthFactor G τ ≤ 1 + 5 * δ := by
    unfold growthFactor; rw [← hS]; linarith
  set g := growthFactor G τ
  have hgpos : 0 < g := by linarith
  -- g^(n-1) < 2
  have hpow : g ^ (G.n - 1) < 2 := by
    calc g ^ (G.n - 1) ≤ (Real.exp (5 * δ)) ^ (G.n - 1) := by
          gcongr
          linarith [Real.add_one_le_exp (5 * δ)]
      _ = Real.exp (5 * δ * (G.n - 1 : ℕ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (1 / 20) := by
          apply Real.exp_le_exp.mpr
          have : ((G.n - 1 : ℕ) : ℝ) ≤ G.n := by
            rw [Nat.cast_sub (by omega)]; simp
          have h1 : δ * G.n ≤ 1 / 100 := by
            rw [le_div_iff₀ (by positivity)] at hδn; nlinarith
          nlinarith
      _ < 2 := by
          rw [← Real.lt_log_iff_exp_lt (by norm_num)]
          linarith [Real.log_two_gt_d9]
  intro s _ b _ hsb
  show 1 / 2 < gridAllocation G τ (s, b)
  unfold gridAllocation
  rw [if_pos hsb]
  simp only
  rw [← zpow_natCast, ← zpow_sub₀ hgpos.ne']
  have hge : g ^ (-((G.n - 1 : ℕ) : ℤ)) ≤
      g ^ ((buyerIndex G τ b : ℤ) - (sellerIndex G τ s : ℤ) - 1 - ((G.n - 1 : ℕ) : ℤ)) := by
    apply zpow_le_zpow_right₀ hg1
    omega
  refine lt_of_lt_of_le ?_ hge
  rw [zpow_neg, zpow_natCast]
  rw [lt_inv_comm₀ (by norm_num) (by positivity)]
  norm_num; linarith

-- Prove2me | solution 1 for BlockchainMarketPower.accepts_nb
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:52:11.274763+00:00
-- url     : https://prove2.me/submissions/e47dce7e-c63a-4e41-af00-10cd25d7bc1f

import Mathlib
import Definitions.hex_a0.hex_9f.Def_BlockchainMarketPower_Model

open BlockchainMarketPower

theorem enb_profit (n : ℕ) (Ψ e' e : ℝ) :
    supplierProfit .NB n Ψ e' e = Real.sqrt e' * Real.sqrt e ^ (n - 1) * Ψ - e' / 2 := by
  simp only [supplierProfit, noRecallProb, rho]; ring

theorem enb_br (K t : ℝ) (hK : 0 ≤ K) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∀ s ∈ Set.Icc (0 : ℝ) 1, K * s - s ^ 2 / 2 ≤ K * t - t ^ 2 / 2) ↔ t = min K 1 := by
  constructor
  · intro h
    rcases le_total K 1 with hK1 | hK1
    · rw [min_eq_left hK1]
      have := h K ⟨hK, hK1⟩
      nlinarith [sq_nonneg (K - t)]
    · rw [min_eq_right hK1]
      have := h 1 ⟨zero_le_one, le_rfl⟩
      by_contra hne
      have : t < 1 := lt_of_le_of_ne ht1 hne
      nlinarith
  · rintro rfl s ⟨hs0, hs1⟩
    rcases le_total K 1 with hK1 | hK1
    · rw [min_eq_left hK1]; nlinarith [sq_nonneg (K - s)]
    · rw [min_eq_right hK1]; nlinarith

theorem enb_sym_iff (n : ℕ) (Ψ e : ℝ) (hΨ : 0 ≤ Ψ) :
    IsSymEffort .NB n Ψ e ↔
      e ∈ Set.Icc (0 : ℝ) 1 ∧ Real.sqrt e = min (Ψ * Real.sqrt e ^ (n - 1)) 1 := by
  unfold IsSymEffort
  simp only [enb_profit]
  constructor
  · rintro ⟨⟨he0, he1⟩, h⟩
    refine ⟨⟨he0, he1⟩, ?_⟩
    have hK : 0 ≤ Ψ * Real.sqrt e ^ (n - 1) := by positivity
    refine (enb_br _ _ hK (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr he1)).1 ?_
    intro s ⟨hs0, hs1⟩
    have := h (s ^ 2) ⟨by positivity, by nlinarith⟩
    rw [Real.sqrt_sq hs0] at this
    have hee : Real.sqrt e ^ 2 = e := Real.sq_sqrt he0
    rw [hee]; linarith
  · rintro ⟨⟨he0, he1⟩, h⟩
    refine ⟨⟨he0, he1⟩, ?_⟩
    have hK : 0 ≤ Ψ * Real.sqrt e ^ (n - 1) := by positivity
    have hb := (enb_br _ _ hK (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr he1)).2 h
    intro e' ⟨he'0, he'1⟩
    have := hb (Real.sqrt e') ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr he'1⟩
    rw [Real.sq_sqrt he'0, Real.sq_sqrt he0] at this
    nlinarith

theorem anb_accepts_iff (n : ℕ) (Ψ e : ℝ) (hΨ : 0 ≤ Ψ) (h : IsSymEffort .NB n Ψ e) :
    Accepts .NB n Ψ e ↔ 0 < e := by
  obtain ⟨⟨he0, he1⟩, ht⟩ := (enb_sym_iff n Ψ e hΨ).1 h
  unfold Accepts
  rw [enb_profit]
  set t := Real.sqrt e with htd
  have het : e = t ^ 2 := (Real.sq_sqrt he0).symm
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hle : t ≤ Ψ * t ^ (n - 1) := by
    calc t = min (Ψ * t ^ (n - 1)) 1 := ht
      _ ≤ _ := min_le_left _ _
  constructor
  · intro hp
    rcases eq_or_lt_of_le ht0 with h0 | h0
    · rw [het, ← h0] at hp ⊢
      rcases Nat.eq_zero_or_pos (n - 1) with hn | hn
      · rw [hn] at hp; norm_num at hp
      · rw [zero_pow hn.ne'] at hp; norm_num at hp
    · rw [het]; positivity
  · intro he
    have h0 : 0 < t := Real.sqrt_pos.mpr he
    rw [het]
    nlinarith

theorem solution (n : ℕ) (hn : 1 ≤ n) (Ψ : ℝ) (hΨ : 0 ≤ Ψ) :
    BlockchainMarketPower.IsSymEffort .NB n Ψ (BlockchainMarketPower.printedEffort .NB n Ψ) ∧
      (BlockchainMarketPower.Accepts .NB n Ψ (BlockchainMarketPower.printedEffort .NB n Ψ) ↔
        n = 1 ∧ 0 < Ψ) ∧
      ∀ e : ℝ, BlockchainMarketPower.IsSymEffort .NB n Ψ e →
        (BlockchainMarketPower.Accepts .NB n Ψ e ↔ 0 < e) := by
  have hsym : IsSymEffort .NB n Ψ (printedEffort .NB n Ψ) := by
    rw [enb_sym_iff n Ψ _ hΨ]
    unfold printedEffort
    split_ifs with h1
    · subst h1
      rw [Nat.sub_self, pow_zero, mul_one]
      rcases le_total Ψ 1 with hΨ1 | hΨ1
      · have : Ψ ^ 2 ≤ 1 := by nlinarith
        rw [min_eq_left this, Real.sqrt_sq hΨ, min_eq_left hΨ1]
        exact ⟨⟨by positivity, this⟩, rfl⟩
      · have : 1 ≤ Ψ ^ 2 := by nlinarith
        rw [min_eq_right this, Real.sqrt_one, min_eq_right hΨ1]
        exact ⟨⟨zero_le_one, le_rfl⟩, rfl⟩
    · refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [Real.sqrt_zero, zero_pow (by omega), mul_zero, min_eq_left zero_le_one]
  refine ⟨hsym, ?_, fun e he => anb_accepts_iff n Ψ e hΨ he⟩
  rw [anb_accepts_iff n Ψ _ hΨ hsym]
  unfold printedEffort
  split_ifs with h1
  · simp only [h1, true_and]
    constructor
    · intro h
      rcases eq_or_lt_of_le hΨ with h0 | h0
      · rw [← h0] at h; norm_num at h
      · exact h0
    · intro h; exact lt_min (by positivity) zero_lt_one
  · simp [h1]

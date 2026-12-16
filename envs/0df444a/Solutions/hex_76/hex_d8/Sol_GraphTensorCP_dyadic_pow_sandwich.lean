-- Prove2me | solution 1 for GraphTensorCP_dyadic_pow_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-16T02:02:26.4057+00:00
-- url     : https://prove2.me/submissions/63954372-322c-4887-979f-ed3aac756a0c

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

private theorem dyadic_floor_bounds {q N : ℕ} (hq : 2 ≤ q) (hN : 1 ≤ N) :
    let d := Nat.floor ((N : ℝ) * Real.logb 2 (q : ℝ))
    1 ≤ d ∧ 2 ^ d ≤ q ^ N ∧ q ^ N ≤ 2 ^ (d + 1) := by
  set Lq : ℝ := Real.logb 2 (q : ℝ)
  have hLq_ge1 : 1 ≤ Lq := by
    dsimp [Lq, Real.logb]
    rw [one_le_div (Real.log_pos one_lt_two)]
    exact Real.log_le_log zero_lt_two (by exact_mod_cast hq)
  set d : ℕ := Nat.floor ((N : ℝ) * Lq)
  have hd_pos : 1 ≤ d := Nat.le_floor (by
    have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    push_cast; nlinarith)
  have hd_le_real : (d : ℝ) ≤ (N : ℝ) * Lq :=
    Nat.floor_le (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; positivity)
  have hd_lt_real : (N : ℝ) * Lq < ((d + 1 : ℕ) : ℝ) := by
    simpa [d] using Nat.lt_floor_add_one ((N : ℝ) * Lq)
  have hq_eq : (q : ℝ) = (2 : ℝ) ^ Lq :=
    (Real.rpow_logb zero_lt_two (by norm_num) (by exact_mod_cast (by omega : 0 < q))).symm
  have h2d_le : 2 ^ d ≤ q ^ N := by
    have hR : ((2 ^ d : ℕ) : ℝ) ≤ ((q ^ N : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 d,
        ← Real.rpow_natCast (q : ℝ) N, hq_eq, ← Real.rpow_mul zero_le_two, mul_comm Lq (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hd_le_real
    exact_mod_cast hR
  have hqN_le : q ^ N ≤ 2 ^ (d + 1) := by
    have hR : ((q ^ N : ℕ) : ℝ) ≤ ((2 ^ (d + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (q : ℝ) N,
        ← Real.rpow_natCast 2 (d + 1), hq_eq, ← Real.rpow_mul zero_le_two, mul_comm Lq (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hd_lt_real.le
    exact_mod_cast hR
  exact ⟨hd_pos, h2d_le, hqN_le⟩

private theorem logb_two_eq_mul_of_pow_sandwich {v₂ vq : ℝ} (hv₂ : 1 ≤ v₂) (hvq : 1 ≤ vq)
    {q : ℕ} (hq : 2 ≤ q)
    (hsand : ∀ N : ℕ, 1 ≤ N →
      let d := Nat.floor ((N : ℝ) * Real.logb 2 (q : ℝ))
      v₂ ^ d ≤ vq ^ N ∧ vq ^ N ≤ v₂ ^ (d + 1)) :
    Real.logb 2 vq = Real.logb 2 (q : ℝ) * Real.logb 2 v₂ := by
  set Lq : ℝ := Real.logb 2 (q : ℝ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLq_pos : 0 < Lq := Real.logb_pos one_lt_two (by exact_mod_cast hq)
  have hnn : 0 ≤ Real.logb 2 v₂ := Real.logb_nonneg one_lt_two hv₂
  have hdiv_sand : ∀ N : ℕ, 1 ≤ N →
      (Nat.floor ((N : ℝ) * Lq) : ℝ) / (N : ℝ) * Real.logb 2 v₂ ≤ Real.logb 2 vq ∧
      Real.logb 2 vq ≤ ((Nat.floor ((N : ℝ) * Lq) + 1 : ℕ) : ℝ) / (N : ℝ) * Real.logb 2 v₂ := by
    intro N hN
    obtain ⟨hf1, hf2⟩ := hsand N hN
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hl1 := Real.log_le_log (pow_pos (by linarith) _) hf1
    have hl2 := Real.log_le_log (pow_pos (by linarith) N) hf2
    rw [Real.log_pow, Real.log_pow] at hl1 hl2
    dsimp [Real.logb]
    have hcancel : Real.log vq / Real.log 2 * ((N : ℝ) * Real.log 2) = (N : ℝ) * Real.log vq := by
      field_simp [hlog2_pos.ne']
    exact ⟨by rw [div_mul_div_comm, div_le_iff₀ (mul_pos hNR_pos hlog2_pos), hcancel]; linarith,
      by rw [div_mul_div_comm, le_div_iff₀ (mul_pos hNR_pos hlog2_pos), hcancel]; linarith⟩
  set B : ℝ := Real.logb 2 v₂ + 1
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hexN : ∀ {ε : ℝ}, 0 < ε →
      ∃ N : ℕ, 1 ≤ N ∧ (0 : ℝ) < (N : ℝ) ∧ (1 / (N : ℝ)) * Real.logb 2 v₂ < ε := fun {ε} hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (B / ε + 1)
    have hN1 : 1 ≤ N := by
      have : 0 < B / ε := div_pos hB_pos hε
      exact_mod_cast (show (1 : ℝ) < (N : ℝ) by linarith).le
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hmul := mul_lt_mul_of_pos_right hN hε; field_simp at hmul
    have hltB : Real.logb 2 v₂ < B := by dsimp [B]; linarith
    exact ⟨N, hN1, hNR_pos, by rw [one_div_mul_eq_div, div_lt_iff₀ hNR_pos]; linarith⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · obtain ⟨N, hN1, hNR_pos, h1N⟩ := hexN hε
    have h2 := (hdiv_sand N hN1).2
    have hdiv_le : ((Nat.floor ((N : ℝ) * Lq) + 1 : ℕ) : ℝ) / (N : ℝ) ≤ Lq + 1 / (N : ℝ) := by
      have hfl_le : (Nat.floor ((N : ℝ) * Lq) : ℝ) ≤ (N : ℝ) * Lq := Nat.floor_le (by positivity)
      push_cast; rw [add_div]; gcongr; rw [div_le_iff₀ hNR_pos]; linarith
    nlinarith [mul_le_mul_of_nonneg_right hdiv_le hnn]
  · obtain ⟨N, hN1, hNR_pos, h1N⟩ := hexN hε
    have h1 := (hdiv_sand N hN1).1
    have hdiv_ge : Lq - 1 / (N : ℝ) ≤ (Nat.floor ((N : ℝ) * Lq) : ℝ) / (N : ℝ) := by
      have hfl_gt := Nat.lt_floor_add_one ((N : ℝ) * Lq)
      rw [le_div_iff₀ hNR_pos, sub_mul, div_mul_cancel₀ _ hNR_pos.ne']; linarith
    nlinarith [mul_le_mul_of_nonneg_right hdiv_ge hnn]

theorem solution {q : ℕ} (hq : 2 ≤ q) :
    (∀ N : ℕ, 1 ≤ N →
      let d := Nat.floor ((N : ℝ) * Real.logb 2 (q : ℝ))
      1 ≤ d ∧ 2 ^ d ≤ q ^ N ∧ q ^ N ≤ 2 ^ (d + 1)) ∧
    (∀ {v₂ vq : ℝ}, 1 ≤ v₂ → 1 ≤ vq →
      (∀ N : ℕ, 1 ≤ N →
        let d := Nat.floor ((N : ℝ) * Real.logb 2 (q : ℝ))
        v₂ ^ d ≤ vq ^ N ∧ vq ^ N ≤ v₂ ^ (d + 1)) →
      Real.logb 2 vq = Real.logb 2 (q : ℝ) * Real.logb 2 v₂) :=
  ⟨fun _ hN => dyadic_floor_bounds hq hN,
   fun hv₂ hvq hsand => logb_two_eq_mul_of_pow_sandwich hv₂ hvq hq hsand⟩

-- Prove2me | solution 1 for IdentityMgmt.FIA.gap_identity
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:05.141372+00:00
-- url     : https://prove2.me/submissions/97d783f4-857d-4711-8d0a-f4cc5327e478

import Mathlib
import Definitions.hex_32.hex_0b.Def_IdentityMgmt_FIA_Model

open IdentityMgmt.FIA

namespace FIAGapAux

/-- Closed form of the market-expansion path: `θ_n = θ_inf + γ ^ n * (θ̃ - θ_inf)`.
The limit `θ_inf = K / (1 - γ)` is the fixed point of the cut-off rule `Φ θ = K + γ θ`. -/
theorem path_closed (P : Profile) (hγ : 1 - P.γ ≠ 0) (n : ℕ) :
    P.path n = P.θinf + P.γ ^ n * (P.θt - P.θinf) := by
  have hK : P.K = P.θinf * (1 - P.γ) := by
    unfold Profile.θinf
    rw [div_mul_cancel₀ _ hγ]
  induction n with
  | zero =>
    unfold Profile.path
    rw [Function.iterate_zero_apply, pow_zero, one_mul, add_sub_cancel]
  | succ n ih =>
    have hstep : P.path (n + 1) = P.Φ (P.path n) := by
      unfold Profile.path
      exact Function.iterate_succ_apply' _ _ _
    rw [hstep, ih]
    unfold Profile.Φ
    rw [hK]
    ring

end FIAGapAux

theorem solution (P : Profile) (hP : P.IsMPE) (hint : P.θt < 1) :
    P.θt - P.θinf =
      P.c * (1 - P.β * P.γ) ^ 2 / (P.β * (1 - P.γ) * (1 + (1 - 2 * P.β) * P.γ)) := by
  obtain ⟨⟨hβ0, hβ1, hγ0, hγ1, -, -, -, hArb, -⟩, -, hPiv⟩ := hP
  -- an interior pivot is indifferent between being active and passive
  have hgain : P.activeGain = 0 := hPiv.1 hint
  -- Step 1: signs, and `K = θ_inf * (1 - γ)`
  have h1β : 0 < 1 - P.β := sub_pos.mpr hβ1
  have h1γ : 0 < 1 - P.γ := sub_pos.mpr hγ1
  have hβγ0 : 0 ≤ P.β * P.γ := mul_nonneg hβ0.le hγ0
  have hβγ1 : P.β * P.γ < 1 := by nlinarith
  have h1βγ : 0 < 1 - P.β * P.γ := sub_pos.mpr hβγ1
  have hK : P.K = P.θinf * (1 - P.γ) := by
    unfold Profile.θinf
    rw [div_mul_cancel₀ _ h1γ.ne']
  -- Step 2: the arbitrage equation at the two end points of `[0, 1]`
  have hA0 := hArb 0 (Set.left_mem_Icc.mpr zero_le_one)
  have hA1 := hArb 1 (Set.right_mem_Icc.mpr zero_le_one)
  simp only [Profile.Ψ, Profile.Φ] at hA0 hA1
  have hlam : P.lam * (1 - P.β * P.γ) = P.β * (1 - P.β) * P.γ * (1 - P.γ) := by
    linear_combination hA1 - hA0
  have hC : P.C + P.lam * P.θinf = 0 := by
    have h : (1 - P.β) * (P.C + P.lam * P.θinf) = 0 := by
      rw [hK] at hA0
      linear_combination hA0 + P.θinf * hlam
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h h1β.ne'
    · exact h
  -- Steps 3 and 4: by the closed form of the path, each term of the series is a
  -- combination of two geometric terms
  have hterm : ∀ n : ℕ, (1 - P.β) * P.pI (n + 1) * P.β ^ (n + 1) =
      P.θinf * (1 - P.β) * P.β * P.β ^ n
        + (P.θt - P.θinf) * ((1 - P.β) * P.γ - P.lam) * (P.β * P.γ) * (P.β * P.γ) ^ n := by
    intro n
    unfold Profile.pI Profile.Ψ
    rw [FIAGapAux.path_closed P h1γ.ne' (n + 1 + 1), FIAGapAux.path_closed P h1γ.ne' (n + 1)]
    rw [mul_sub, mul_div_cancel₀ _ h1β.ne']
    linear_combination (-(P.β ^ (n + 1))) * hC
  -- Step 5: the value of the series
  have hsum : HasSum (fun n : ℕ => (1 - P.β) * P.pI (n + 1) * P.β ^ (n + 1))
      (P.θinf * (1 - P.β) * P.β * (1 - P.β)⁻¹
        + (P.θt - P.θinf) * ((1 - P.β) * P.γ - P.lam) * (P.β * P.γ) * (1 - P.β * P.γ)⁻¹) := by
    have h1 := (hasSum_geometric_of_lt_one hβ0.le hβ1).mul_left (P.θinf * (1 - P.β) * P.β)
    have h2 := (hasSum_geometric_of_lt_one hβγ0 hβγ1).mul_left
      ((P.θt - P.θinf) * ((1 - P.β) * P.γ - P.lam) * (P.β * P.γ))
    have h3 := h1.add h2
    rw [show (fun n : ℕ => (1 - P.β) * P.pI (n + 1) * P.β ^ (n + 1)) = fun n : ℕ =>
      P.θinf * (1 - P.β) * P.β * P.β ^ n
        + (P.θt - P.θinf) * ((1 - P.β) * P.γ - P.lam) * (P.β * P.γ) * (P.β * P.γ) ^ n
      from funext hterm]
    exact h3
  unfold Profile.activeGain at hgain
  rw [hsum.tsum_eq] at hgain
  -- Step 6: solve the pivot equation for `θ̃ - θ_inf`
  have hu : (1 - P.β) * (1 - P.β)⁻¹ = 1 := mul_inv_cancel₀ h1β.ne'
  have hv : (1 - P.β * P.γ) * (1 - P.β * P.γ)⁻¹ = 1 := mul_inv_cancel₀ h1βγ.ne'
  have hμ : ((1 - P.β) * P.γ - P.lam) * (1 - P.β * P.γ) = (1 - P.β) ^ 2 * P.γ := by
    linear_combination -hlam
  have h3 : 0 < 1 + (1 - 2 * P.β) * P.γ := by nlinarith [mul_nonneg hγ0 h1β.le]
  have hden : P.β * (1 - P.γ) * (1 + (1 - 2 * P.β) * P.γ) ≠ 0 :=
    (mul_pos (mul_pos hβ0 h1γ) h3).ne'
  rw [eq_div_iff hden]
  linear_combination (1 - P.β * P.γ) ^ 2 * hgain
    + (1 - P.β * P.γ) ^ 2 * P.θinf * P.β * hu
    + (P.θt - P.θinf) * P.β * P.γ ^ 2 * (1 - P.β) ^ 2 * hv
    + (P.θt - P.θinf) * P.β * P.γ * (1 - P.β * P.γ) * (1 - P.β * P.γ)⁻¹ * hμ

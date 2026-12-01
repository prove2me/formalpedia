-- Prove2me | solution 1 for IntMul.Kappa.near_sqrt_log_fixed
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-11-30T22:31:24.883793+00:00
-- url     : https://prove2.me/submissions/7fe931e3-ab08-4c8c-b46b-9db4b6b46efb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_47.hex_ff.Def_IntMul_MultitapeModel
import Theorems.hex_14.hex_ed.Thm_IntMul_Kappa_near_sqrt_log_vanishing

open Filter

/-- Theorem 5.1 of the November 24, 2026 OpenAI preprint, fixed-exponent form.

The proof reduces to the `1/2 + o(1)` form `IntMul.Kappa.near_sqrt_log_vanishing`.
Given `θ > 1/2`, the vanishing excess `δ n` is eventually below
`θ - 1/2` and above `-1/2`, so the exponent `1/2 + δ n` lies in `[0, θ]`.
The bases satisfy `1 + log n ≤ (1 + log 2) · lg n` for `n ≥ 1`, and both
sides are at least one, so monotonicity of real powers gives
`(1 + log n)^(1/2+δ n) ≤ (1 + log 2)^θ · (lg n)^θ`.  The constant
`(1 + log 2)^θ` is the required `C`. -/
theorem solution (θ : ℝ) (hθ : (1 / 2 : ℝ) < θ) :
    ∃ (M : IntMul.MultitapeTM) (C : ℝ) (n₀ : ℕ),
      0 < C ∧
      (∀ n : ℕ, 1 ≤ n → ∃ T : ℝ, IntMul.MultipliesAt M n T) ∧
      (∀ n : ℕ, n₀ ≤ n →
        IntMul.MultipliesAt M n
          (C * (n : ℝ) * (IntMul.lg n : ℝ) ^ θ)) := by
  obtain ⟨M, δ, hcorr, hδ, hev⟩ := IntMul.Kappa.near_sqrt_log_vanishing
  have hε : (0 : ℝ) < θ - 1 / 2 := by linarith
  have hδlt : ∀ᶠ n : ℕ in atTop, δ n < θ - 1 / 2 :=
    (tendsto_order.1 hδ).2 (θ - 1 / 2) hε
  have hδgt : ∀ᶠ n : ℕ in atTop, -(1 / 2 : ℝ) < δ n :=
    (tendsto_order.1 hδ).1 (-(1 / 2)) (by norm_num)
  have hev' : ∀ᶠ n : ℕ in atTop,
      δ n < θ - 1 / 2 ∧ -(1 / 2 : ℝ) < δ n ∧
        IntMul.MultipliesAt M n
          ((n : ℝ) * (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + δ n)) :=
    hδlt.and (hδgt.and hev)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev'
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hKpos : 0 < 1 + Real.log 2 := by linarith
  refine ⟨M, (1 + Real.log 2) ^ θ, max N 1, ?_, hcorr, ?_⟩
  · exact Real.rpow_pos_of_pos hKpos θ
  · intro n hn
    have hNn : N ≤ n := le_trans (le_max_left N 1) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    obtain ⟨hδn_lt, hδn_gt, hbound⟩ := hN n hNn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlg1 : (1 : ℝ) ≤ (IntMul.lg n : ℝ) := by
      exact_mod_cast le_max_right (Nat.clog 2 n) 1
    have hlog_le : Real.log (n : ℝ) ≤ Real.log 2 * (IntMul.lg n : ℝ) := by
      have hle : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n : ℕ) := by
        exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) n
      calc Real.log (n : ℝ)
          ≤ Real.log ((2 : ℝ) ^ (Nat.clog 2 n : ℕ)) :=
            Real.log_le_log hnpos hle
        _ = (Nat.clog 2 n : ℝ) * Real.log 2 := by
            rw [Real.log_pow]
        _ ≤ (IntMul.lg n : ℝ) * Real.log 2 := by
            have hc : (Nat.clog 2 n : ℝ) ≤ (IntMul.lg n : ℝ) := by
              exact_mod_cast le_max_left (Nat.clog 2 n) 1
            exact mul_le_mul_of_nonneg_right hc (le_of_lt hlog2pos)
        _ = Real.log 2 * (IntMul.lg n : ℝ) := by ring
    have hbase : 1 + Real.log (n : ℝ) ≤
        (1 + Real.log 2) * (IntMul.lg n : ℝ) := by
      nlinarith [hlog_le, hlg1, hlog2pos]
    have hbase_nonneg : 0 ≤ 1 + Real.log (n : ℝ) := by
      have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      linarith
    have hKL_ge1 : (1 : ℝ) ≤ (1 + Real.log 2) * (IntMul.lg n : ℝ) := by
      nlinarith [hKpos, hlg1]
    have hexp0 : 0 ≤ (1 / 2 : ℝ) + δ n := by linarith
    have hexpθ : (1 / 2 : ℝ) + δ n ≤ θ := by linarith
    have hpow1 : (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + δ n) ≤
        ((1 + Real.log 2) * (IntMul.lg n : ℝ)) ^ ((1 / 2 : ℝ) + δ n) :=
      Real.rpow_le_rpow hbase_nonneg hbase hexp0
    have hpow2 : ((1 + Real.log 2) * (IntMul.lg n : ℝ)) ^ ((1 / 2 : ℝ) + δ n) ≤
        ((1 + Real.log 2) * (IntMul.lg n : ℝ)) ^ θ :=
      Real.rpow_le_rpow_of_exponent_le hKL_ge1 hexpθ
    have hpow3 : ((1 + Real.log 2) * (IntMul.lg n : ℝ)) ^ θ =
        (1 + Real.log 2) ^ θ * (IntMul.lg n : ℝ) ^ θ := by
      rw [Real.mul_rpow (le_of_lt hKpos) (by positivity)]
    have hpow : (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + δ n) ≤
        (1 + Real.log 2) ^ θ * (IntMul.lg n : ℝ) ^ θ := by
      calc (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + δ n)
          ≤ ((1 + Real.log 2) * (IntMul.lg n : ℝ)) ^ ((1 / 2 : ℝ) + δ n) := hpow1
        _ ≤ ((1 + Real.log 2) * (IntMul.lg n : ℝ)) ^ θ := hpow2
        _ = (1 + Real.log 2) ^ θ * (IntMul.lg n : ℝ) ^ θ := hpow3
    have hTle : (n : ℝ) * (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + δ n) ≤
        (1 + Real.log 2) ^ θ * (n : ℝ) * (IntMul.lg n : ℝ) ^ θ := by
      calc (n : ℝ) * (1 + Real.log (n : ℝ)) ^ ((1 / 2 : ℝ) + δ n)
          ≤ (n : ℝ) * ((1 + Real.log 2) ^ θ * (IntMul.lg n : ℝ) ^ θ) :=
            mul_le_mul_of_nonneg_left hpow (le_of_lt hnpos)
        _ = (1 + Real.log 2) ^ θ * (n : ℝ) * (IntMul.lg n : ℝ) ^ θ := by ring
    intro x y hx hy
    obtain ⟨t, ht, hhalt⟩ := hbound x y hx hy
    exact ⟨t, le_trans ht hTle, hhalt⟩

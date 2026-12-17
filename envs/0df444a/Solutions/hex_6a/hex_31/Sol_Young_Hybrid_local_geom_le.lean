-- Prove2me | solution 1 for Young.Hybrid.local_geom_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:41:54.435362+00:00
-- url     : https://prove2.me/submissions/1ef0d941-ed36-4fa9-ae3c-01300558c0fc

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_7f.hex_41.Def_Young_Hybrid_Multiplicity
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Mathlib

/-!
# Multiplicity of the outer tuples (Theorem 1.5, stage C: (4.25))

For a fixed modulus `q₁`, the outer tuple `outer q₁ q₂` depends only on the `q₁`-smooth part of
`q₂` (`outer_eq_sp`). So the number of outer tuples met as `q₂` runs over `[1, Q]` is at most
the number of `q₁`-smooth `g ≤ Q`, which is `≪_ε (q₁ Q)^ε` by Rankin's trick
(`card_smooth_le`): `#{g ≤ Q} ≤ Q^ε Σ_{g | q₁^Q} g^{-ε} = Q^ε ∏_{p | q₁} Σ_e p^{-eε}`.
-/

open Finset Real

namespace Young.Hybrid

/-! ### Rankin's trick -/









theorem geom_le_inv {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    ∑ e ∈ range n, x ^ e ≤ 1 / (1 - x) := by
  rw [geom_sum_eq h1.ne]
  have e : (x ^ n - 1) / (x - 1) = (1 - x ^ n) / (1 - x) := by
    rw [← neg_sub, ← neg_sub 1 x, neg_div_neg_eq]
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg h0 n]) (by linarith)





/-! ### The outer tuple depends only on smooth parts -/



























end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid

/-- The local factor: `Σ_{e < n} p^{-eε} ≤ c_p · (p^v)^ε` for `v ≥ 1`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) {v : ℕ} (hv : 1 ≤ v) (n : ℕ) :
    ∑ e ∈ range n, ((p : ℝ) ^ (-ε)) ^ e ≤
      (if (2 : ℝ) ≤ (p : ℝ) ^ ε then 1 else 1 / (1 - (2 : ℝ) ^ (-ε))) *
        ((p : ℝ) ^ v) ^ ε := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hx0 : 0 ≤ (p : ℝ) ^ (-ε) := by positivity
  have hpe : 1 < (p : ℝ) ^ ε := Real.one_lt_rpow (by linarith) hε
  have hx1 : (p : ℝ) ^ (-ε) < 1 := by
    rw [Real.rpow_neg hp0.le]; exact inv_lt_one_of_one_lt₀ hpe
  have hpv : (p : ℝ) ^ ε ≤ ((p : ℝ) ^ v) ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith [show (1 : ℝ) ≤ v by exact_mod_cast hv])
  have hpv1 : 1 ≤ ((p : ℝ) ^ v) ^ ε := le_trans hpe.le hpv
  refine (geom_le_inv hx0 hx1 n).trans ?_
  split_ifs with h
  · have : 1 / (1 - (p : ℝ) ^ (-ε)) ≤ 2 := by
      rw [div_le_iff₀ (by linarith), Real.rpow_neg hp0.le]
      have : ((p : ℝ) ^ ε)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num), one_div, inv_inv]; exact h
      linarith
    linarith
  · have h2 : (2 : ℝ) ^ (-ε) < 1 := by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hε)
    have hle : (p : ℝ) ^ (-ε) ≤ (2 : ℝ) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
    have : 1 / (1 - (p : ℝ) ^ (-ε)) ≤ 1 / (1 - (2 : ℝ) ^ (-ε)) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hc : 0 ≤ 1 / (1 - (2 : ℝ) ^ (-ε)) := by
      have : 0 < 1 - (2 : ℝ) ^ (-ε) := by linarith
      positivity
    nlinarith

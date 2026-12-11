-- Prove2me | solution 1 for ShadowTomography.QuantumLB.entropy_sigma_lower
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T22:11:34.930693+00:00
-- url     : https://prove2.me/submissions/b7b71695-11e5-44d1-9818-bd489f350ed7

import Mathlib
import Definitions.hex_e9.hex_88.Def_ShadowTomography_QuantumLB_IsHalfProjector
import Definitions.hex_39.hex_c8.Def_ShadowTomography_QuantumLB_sigmaState
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Theorems.hex_bd.hex_12.Thm_ShadowTomography_QuantumLB_entropy_sigma

namespace ShadowTomography.QuantumLB

/-- Scalar deficit bound: for `0 ≤ ε ≤ 1/6`,
`1 - (1/2+3ε)log₂(1/(1/2+3ε)) - (1/2-3ε)log₂(1/(1/2-3ε)) ≤ 52 ε²`.
In nats each term `p·log(2p) ≤ p(2p-1)` (from `log r ≤ r-1`), and with
`p = 1/2+3ε`, `q = 1/2-3ε` the sum is `36ε²`; dividing by `ln 2 ≥ 0.6931`
gives `≤ 52ε²`. The endpoint `q=0` has `0·log₂(1/0)=0` in Lean (`logb 2 0 = 0`
and `1/0 = 0`), and the bound is even easier there. -/
theorem deficit_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 6) :
    1 - (1 / 2 + 3 * ε) * Real.logb 2 (1 / (1 / 2 + 3 * ε))
        - (1 / 2 - 3 * ε) * Real.logb 2 (1 / (1 / 2 - 3 * ε)) ≤ 52 * ε ^ 2 := by
  set p : ℝ := 1 / 2 + 3 * ε with hp_def
  set q : ℝ := 1 / 2 - 3 * ε with hq_def
  have hp : 0 < p := by rw [hp_def]; linarith
  have hq : 0 ≤ q := by rw [hq_def]; linarith
  have hpq : p + q = 1 := by rw [hp_def, hq_def]; ring
  have hln2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hln2pos : (0 : ℝ) < Real.log 2 := by linarith
  -- rewrite logb terms in nats
  have hb : ∀ r : ℝ, Real.logb 2 (1 / r) = - Real.log r / Real.log 2 := by
    intro r
    rw [Real.logb, one_div, Real.log_inv]
  rw [hb p, hb q]
  -- goal: 1 - p*(-log p / log2) - q*(-log q / log2) ≤ 52 ε²
  -- multiply through: suffices nats deficit ≤ 36 ε² and 36/ln2 ≤ 52
  have hlogp : p * Real.log (2 * p) ≤ p * (2 * p - 1) := by
    apply mul_le_mul_of_nonneg_left _ hp.le
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 * p by positivity)
    linarith
  have hlogq : q * Real.log (2 * q) ≤ q * (2 * q - 1) := by
    rcases eq_or_lt_of_le hq with h0 | hpos
    · simp [← h0]
    · apply mul_le_mul_of_nonneg_left _ hpos.le
      have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 * q by positivity)
      linarith
  -- p*log(2p) + q*log(2q) = p*(log2+log p) + q*(log2+log q) [q>0 case; q=0 term is 0*log0=0]
  have hsum_nat : p * Real.log p + q * Real.log q ≤ 36 * ε ^ 2 - Real.log 2 := by
    have h2p : Real.log (2 * p) = Real.log 2 + Real.log p := by
      rw [Real.log_mul (by norm_num) hp.ne']
    have h2q : q * Real.log (2 * q) = q * Real.log 2 + q * Real.log q := by
      rcases eq_or_lt_of_le hq with h0 | hpos
      · simp [← h0]
      · rw [Real.log_mul (by norm_num) hpos.ne']; ring
    have h := add_le_add hlogp hlogq
    rw [h2p] at h
    -- h : p*(log2+logp) + q*log(2q) ≤ p*(2p-1)+q*(2q-1)
    have hsum_id : p * (2 * p - 1) + q * (2 * q - 1) = 36 * ε ^ 2 := by
      rw [hp_def, hq_def]; ring
    have hlog2term : p * (Real.log 2 + Real.log p) + (q * Real.log 2 + q * Real.log q)
        = (p + q) * Real.log 2 + (p * Real.log p + q * Real.log q) := by ring
    rw [h2q, hsum_id] at h
    have hrewrite : p * (Real.log 2 + Real.log p) + (q * Real.log 2 + q * Real.log q)
        = Real.log 2 + (p * Real.log p + q * Real.log q) := by
      have h3 : (p + q) * Real.log 2 = Real.log 2 := by rw [hpq, one_mul]
      linear_combination h3
    rw [hrewrite] at h
    linarith
  -- bits deficit = -(p log p + q log q)/log 2 - ... precisely:
  -- LHS = 1 + (p log p + q log q)/log2 ≤ 1 + (36ε² - log2)/log2 = 36ε²/log2 ≤ 52ε²
  have h36 : (36:ℝ) / Real.log 2 ≤ 52 := by
    rw [div_le_iff₀ hln2pos]
    nlinarith [hln2]
  have hε2 : (0:ℝ) ≤ ε ^ 2 := sq_nonneg ε
  have key : 1 + (p * Real.log p + q * Real.log q) / Real.log 2 ≤ 36 * ε ^ 2 / Real.log 2 := by
    rw [le_div_iff₀ hln2pos] at *
    have := hsum_nat
    have h2 : (1 + (p * Real.log p + q * Real.log q) / Real.log 2) * Real.log 2
        = Real.log 2 + (p * Real.log p + q * Real.log q) := by field_simp
    rw [h2]
    linarith
  have hfinal : 36 * ε ^ 2 / Real.log 2 ≤ 52 * ε ^ 2 := by
    have : 36 * ε ^ 2 / Real.log 2 = (36 / Real.log 2) * ε ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h36 hε2
  calc 1 - p * (-Real.log p / Real.log 2) - q * (-Real.log q / Real.log 2)
      = 1 + (p * Real.log p + q * Real.log q) / Real.log 2 := by field_simp; ring
    _ ≤ 36 * ε ^ 2 / Real.log 2 := key
    _ ≤ 52 * ε ^ 2 := hfinal

theorem entropy_sigma_lower_proved :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (P : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ),
      2 ≤ N → IsHalfProjector P → 0 ≤ ε → ε ≤ 1 / 6 →
        Real.logb 2 N - C * ε ^ 2 ≤ vnEntropy (sigmaState P ε) := by
  refine ⟨52, by norm_num, ?_⟩
  intro N P ε hN hP hε0 hε1
  rw [entropy_sigma hN P hP ε hε0 hε1]
  have h := deficit_le hε0 hε1
  linarith

end ShadowTomography.QuantumLB

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (P : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ),
      2 ≤ N → ShadowTomography.QuantumLB.IsHalfProjector P → 0 ≤ ε → ε ≤ 1 / 6 →
        Real.logb 2 N - C * ε ^ 2 ≤ ShadowTomography.QuantumLB.vnEntropy (ShadowTomography.QuantumLB.sigmaState P ε) :=
  ShadowTomography.QuantumLB.entropy_sigma_lower_proved


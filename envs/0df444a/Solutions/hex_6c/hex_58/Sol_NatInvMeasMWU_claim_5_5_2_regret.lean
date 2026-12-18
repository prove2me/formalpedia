-- Prove2me | solution 1 for NatInvMeasMWU.claim_5_5_2_regret
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:37:58.966953+00:00
-- url     : https://prove2.me/submissions/e0a7fe48-1d4e-44fd-8069-5c636a1e9c59

import Theorems.hex_82.hex_b4.Thm_NatInvMeasMWU_theorem_4_1
import Theorems.hex_07.hex_25.Thm_NatInvMeasMWU_mwu_cumulative_deviation_bounded
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace MWUFacts
open NatInvMeasMWU

theorem fMWI_continuous (a b : ℝ) : Continuous (fMWI a b) := by
  have hc : ContinuousOn (fMW a b) unitInterval := by
    intro x hx
    obtain ⟨h0, h1⟩ := hx
    have hE : 0 < Real.exp (a * (x - b)) := Real.exp_pos _
    have hD : x + (1 - x) * Real.exp (a * (x - b)) ≠ 0 := by
      rcases eq_or_lt_of_le h0 with h | h
      · subst h; simpa using (Real.exp_pos (a * (0 - b))).ne'
      · have : 0 ≤ (1 - x) * Real.exp (a * (x - b)) := mul_nonneg (by linarith) hE.le
        linarith
    unfold fMW
    exact (continuousAt_id.div (continuousAt_id.add ((continuousAt_const.sub continuousAt_id).mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul
        (continuousAt_id.sub continuousAt_const))))) hD).continuousWithinAt
  exact hc.mapsToRestrict (fMW_mapsTo a b)

theorem coe_iterate (a b : ℝ) (x : unitInterval) (k : ℕ) :
    (((fMWI a b)^[k] x : unitInterval) : ℝ) = mwuTraj a b x k := by
  induction k with
  | zero => simp [mwuTraj]
  | succ k ih =>
    rw [Function.iterate_succ_apply', mwuTraj, Function.iterate_succ_apply', ← mwuTraj, ← ih]
    rfl

theorem fMW_fixed (a b : ℝ) : fMW a b b = b := by
  simp [fMW]

end MWUFacts

open NatInvMeasMWU MWUFacts

namespace RegretAux

/-- Regret identity: `R_T = N ∑ (x_n - b)^2 - N min((1-b) D, -b D)` with `D = ∑ (x_n - b)`. -/
theorem regret_sub_bound (N a b x : ℝ) (hN : 0 < N) (hb0 : 0 < b) (hb1 : b < 1) (T : ℕ) :
    |regret N a b x T - N * ∑ n ∈ Finset.range T, (mwuTraj a b x n - b) ^ 2| ≤
      N * |∑ n ∈ Finset.range T, (mwuTraj a b x n - b)| := by
  set m := mwuTraj a b x with hm
  set D := ∑ n ∈ Finset.range T, (m n - b) with hD
  set Q := ∑ n ∈ Finset.range T, (m n - b) ^ 2 with hQ
  have hTc : ((T : ℕ) : ℝ) * (N * b * (1 - b)) = ∑ n ∈ Finset.range T, N * b * (1 - b) := by
    simp
  have hA : ∑ n ∈ Finset.range T, cost1 N b (m n) =
      T * (N * b * (1 - b)) + (1 - b) * N * D := by
    rw [hTc, hD, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by simp only [cost1]; ring
  have hB : ∑ n ∈ Finset.range T, cost2 N b (m n) =
      T * (N * b * (1 - b)) + (-b * N) * D := by
    rw [hTc, hD, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by simp only [cost2]; ring
  have hC : ∑ n ∈ Finset.range T, (m n * cost1 N b (m n) + (1 - m n) * cost2 N b (m n)) =
      N * Q + T * (N * b * (1 - b)) := by
    rw [hTc, hQ, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by simp only [cost1, cost2]; ring
  have hR : regret N a b x T = N * Q + T * (N * b * (1 - b)) -
      min (T * (N * b * (1 - b)) + (1 - b) * N * D) (T * (N * b * (1 - b)) + (-b * N) * D) := by
    rw [← hA, ← hB, ← hC]; rfl
  rw [hR, min_add_add_left]
  have e : N * Q + ↑T * (N * b * (1 - b)) - (↑T * (N * b * (1 - b)) +
      min ((1 - b) * N * D) (-b * N * D)) - N * Q = -min ((1 - b) * N * D) (-b * N * D) := by ring
  rw [e, abs_neg]
  have h1 : |(1 - b) * N * D| ≤ N * |D| := by
    rw [abs_mul, abs_mul, abs_of_pos hN, abs_of_pos (by linarith : (0:ℝ) < 1 - b)]
    have := mul_nonneg hN.le (abs_nonneg D)
    nlinarith [mul_nonneg hb0.le this]
  have h2 : |(-b * N) * D| ≤ N * |D| := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hN, abs_of_pos hb0]
    have := mul_nonneg hN.le (abs_nonneg D)
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - b) this]
  rcases min_choice ((1 - b) * N * D) (-b * N * D) with h | h <;> rw [h]
  · exact h1
  · exact h2

end RegretAux

open RegretAux

theorem solution (N a b : ℝ) (hN : 0 < N) (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (x : unitInterval) (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) < 1) :
    Tendsto (fun T : ℕ => regret N a b x T / T -
        N * ((T : ℝ)⁻¹ * ∑ n ∈ Finset.range T, (mwuTraj a b x n - b) ^ 2)) atTop (𝓝 0) ∧
    (∀ (Tseq : ℕ → ℕ) (L : ℝ), Tendsto Tseq atTop atTop →
      Tendsto (fun i : ℕ => regret N a b x (Tseq i) / (Tseq i : ℝ)) atTop (𝓝 L) →
      ∃ μ : Measure unitInterval, IsProbabilityMeasure μ ∧ μ (omegaLim (fMWI a b) x) = 1 ∧
        MeasurePreserving (fMWI a b) μ μ ∧ L = N * ∫ t, ((t : ℝ) - b) ^ 2 ∂μ ∧ 0 ≤ L) ∧
    ∀ T : ℕ, regret N a b b T = 0 := by
  obtain ⟨-, C, hC⟩ := mwu_cumulative_deviation_bounded a b ha hb0 hb1 x hx0 hx1
  have hpart1 : Tendsto (fun T : ℕ => regret N a b x T / T -
      N * ((T : ℝ)⁻¹ * ∑ n ∈ Finset.range T, (mwuTraj a b x n - b) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun T : ℕ => (T : ℝ)⁻¹ * (N * C)) (fun T => ?_) ?_
    · have e : regret N a b x T / T -
          N * ((T : ℝ)⁻¹ * ∑ n ∈ Finset.range T, (mwuTraj a b x n - b) ^ 2) =
          (T : ℝ)⁻¹ * (regret N a b x T - N * ∑ n ∈ Finset.range T, (mwuTraj a b x n - b) ^ 2) := by
        ring
      rw [e, norm_mul, norm_inv, Real.norm_natCast, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (regret_sub_bound N a b x hN hb0 hb1 T).trans
        (mul_le_mul_of_nonneg_left (hC T) hN.le)
    · simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (N * C)
  refine ⟨hpart1, ?_, ?_⟩
  · intro Tseq L hT hL
    have hQ : Tendsto (fun i : ℕ => N * ((Tseq i : ℝ)⁻¹ *
        ∑ n ∈ Finset.range (Tseq i), (mwuTraj a b x n - b) ^ 2)) atTop (𝓝 L) := by
      have := hL.sub (hpart1.comp hT)
      simp only [sub_zero] at this
      refine this.congr (fun i => ?_)
      simp only [Function.comp]
      ring
    have hy : Tendsto (fun i : ℕ => timeAvg (fMWI a b) (fun t : unitInterval => ((t : ℝ) - b) ^ 2)
        (Tseq i) x) atTop (𝓝 (L / N)) := by
      have := hQ.div_const N
      refine this.congr (fun i => ?_)
      simp only [timeAvg, coe_iterate]
      field_simp
    obtain ⟨μ, hμp, hμω, hμint, hμinv⟩ := theorem_4_1 (fMWI a b) (fMWI_continuous a b)
      (fun t : unitInterval => ((t : ℝ) - b) ^ 2)
      ((continuous_subtype_val.sub continuous_const).pow 2) x Tseq hT (L / N) hy
    refine ⟨μ, hμp, hμω, hμinv, ?_, ?_⟩
    · rw [hμint]; field_simp
    · have : 0 ≤ ∫ t, ((t : unitInterval) - b : ℝ) ^ 2 ∂μ :=
        integral_nonneg fun t => sq_nonneg _
      rw [hμint] at this
      have := mul_nonneg hN.le this
      rwa [mul_div_cancel₀ L hN.ne'] at this
  · intro T
    have hfix : ∀ n, mwuTraj a b b n = b := fun n => Function.iterate_fixed (fMW_fixed a b) n
    simp only [regret, hfix, cost1, cost2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have e1 : (T : ℝ) * (b * ((1 - b) * N * b) + (1 - b) * (b * N * (1 - b))) =
        (T : ℝ) * ((1 - b) * N * b) := by ring
    have e2 : (T : ℝ) * (b * N * (1 - b)) = (T : ℝ) * ((1 - b) * N * b) := by ring
    rw [e1, e2, min_self, sub_self]

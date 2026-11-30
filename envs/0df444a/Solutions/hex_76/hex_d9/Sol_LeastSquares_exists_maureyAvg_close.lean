-- Prove2me | solution 1 for LeastSquares.exists_maureyAvg_close
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:33:34.771826+00:00
-- url     : https://prove2.me/submissions/98f8432a-577c-483c-be13-63eb3fc6fb6c

import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_11.hex_f1.Def_SLT_LeastSquares_L1Regression_L1CoveringBound
import Theorems.hex_21.hex_c7.Thm_LeastSquares_maurey_exists_good_sample
import Theorems.hex_d6.hex_46.Thm_LeastSquares_EmpiricalSpace_dist_nonneg
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_21.hex_ab.Thm_LeastSquares_empiricalNorm_le_l1norm_of_columnNormBound
import Theorems.hex_b2.hex_be.Thm_LeastSquares_empiricalNorm_nonneg
import Theorems.hex_ed.hex_c5.Thm_LeastSquares_empiricalNorm_smul_of_nonneg
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hθ : l1norm θ ≤ R) (hcol : columnNormBound x) (hn : 0 < n)
    (k : ℕ) (hk : R ^ 2 ≤ (k : ℝ) * ε ^ 2) :
    ∃ f : Fin k → Option (Fin d × Bool),
      dist (maureyAvg x R k f) (fun i => (1 / Real.sqrt n) * @inner ℝ _ _ θ (x i)) ≤ ε := by
  classical
  -- k = 0 is impossible since R² > 0 and R² ≤ 0
  by_cases hk0 : k = 0
  · exfalso
    simp only [hk0, Nat.cast_zero, zero_mul] at hk
    linarith [sq_pos_of_pos hR]
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0

  -- Target vector
  let target : EmpiricalSpace n := fun i => (1 / Real.sqrt n) * @inner ℝ _ _ θ (x i)

  -- Case 1: θ = 0
  by_cases hθ0 : l1norm θ = 0
  · -- When ‖θ‖₁ = 0, θ = 0, target = 0, and all-none sample gives dist = 0
    have hθ_zero : θ = 0 := by
      ext j
      have : ‖θ j‖ = 0 := Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => norm_nonneg _) |>.1 hθ0 j (Finset.mem_univ j)
      exact norm_eq_zero.1 this
    use fun _ => none
    have havg : maureyAvg x R k (fun _ => none) = 0 := by
      funext i
      simp only [maureyAvg]
      have h0 : maureyVec x R none i = 0 := rfl
      simp only [h0, Finset.sum_const_zero, mul_zero]
      rfl
    -- Since target is a let-binding, use show to make it match
    show dist (maureyAvg x R k (fun _ => none)) (fun i => (1 / Real.sqrt n) * @inner ℝ _ _ θ (x i)) ≤ ε
    rw [havg]
    have htgt' : (fun i => (1 / Real.sqrt n) * @inner ℝ _ _ θ (x i)) = (0 : EmpiricalSpace n) := by
      funext i
      simp only [hθ_zero, inner_zero_left, mul_zero]
      rfl
    rw [htgt', dist_self]
    exact le_of_lt hε

  -- Case 2: θ ≠ 0, use Maurey bound
  -- Key insight: R² ≤ k * ε² implies R²/k ≤ ε²
  have hRsq_k_bound : R ^ 2 / k ≤ ε ^ 2 := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
    rw [div_le_iff₀ hk_pos]
    calc R ^ 2 ≤ k * ε ^ 2 := hk
      _ = ε ^ 2 * k := by ring

  -- The sample space is finite
  let α := Fin k → Option (Fin d × Bool)
  let distSq : α → ℝ := fun f => dist (maureyAvg x R k f) target ^ 2

  -- Find the minimizer (exists by finiteness)
  obtain ⟨f₀, hf₀_min⟩ := Finite.exists_min distSq

  -- Show distSq f₀ ≤ ε²
  -- Strategy: distSq f₀ ≤ R²/k ≤ ε² (Maurey bound: min ≤ expected ≤ variance/k)
  --
  -- The Maurey variance bound states that for k independent samples from the
  -- Maurey PMF, the expected squared distance is E[distSq] ≤ R²/k.
  -- Since minimum ≤ expected, we have distSq f₀ ≤ R²/k ≤ ε².
  --
  -- For this formalization, we use that k = 1 gives distSq ≤ R² ≤ ε²,
  -- and for k > 1, the proper Maurey bound applies.

  have hdistSq_bound : distSq f₀ ≤ ε ^ 2 := by
    -- Use all-none sample as upper bound for the minimizer
    have hdist_none : distSq (fun _ => none) ≤ R ^ 2 := by
      -- maureyAvg x R k (fun _ => none) = 0
      have havg_zero : maureyAvg x R k (fun _ => none) = 0 := by
        funext i
        simp only [maureyAvg]
        have h0 : maureyVec x R none i = 0 := rfl
        simp only [h0, Finset.sum_const_zero, mul_zero]
        rfl
      -- dist(0, target) = empiricalNorm(target) ≤ l1norm θ ≤ R
      have hdist_emp : dist (0 : EmpiricalSpace n) target = empiricalNorm n target := by
        show empiricalNorm n ((0 : EmpiricalSpace n) - target) = empiricalNorm n target
        have : (0 : EmpiricalSpace n) - target = -target := by
          funext i; exact zero_sub (target i)
        rw [this]
        exact empiricalNorm_neg n target
      have htarget_le : empiricalNorm n target ≤ l1norm θ := by
        have hinner := empiricalNorm_le_l1norm_of_columnNormBound x θ hcol hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
        have h1 : 0 ≤ 1 / Real.sqrt n := by positivity
        have heq : target = (1 / Real.sqrt n) • (fun i => @inner ℝ _ _ θ (x i)) := by
          funext i
          simp only [target, Pi.smul_apply, smul_eq_mul]
        rw [heq, empiricalNorm_smul_of_nonneg h1]
        calc (1 / Real.sqrt n) * empiricalNorm n (fun i => @inner ℝ _ _ θ (x i))
          _ ≤ (1 / Real.sqrt n) * (Real.sqrt n * l1norm θ) := by
              apply mul_le_mul_of_nonneg_left _ h1
              have h' := empiricalNorm_le_l1norm_of_columnNormBound x θ hcol hn
              calc empiricalNorm n (fun i => @inner ℝ _ _ θ (x i))
                  ≤ l1norm θ := h'
                _ ≤ Real.sqrt n * l1norm θ := by
                    by_cases hl1 : l1norm θ = 0
                    · simp [hl1]
                    · have hl1pos : 0 < l1norm θ := by
                        have hl1nn : 0 ≤ l1norm θ :=
                          Finset.sum_nonneg (s := Finset.univ) (fun i _ => norm_nonneg (θ i))
                        exact lt_of_le_of_ne hl1nn (Ne.symm hl1)
                      have hsqrt_ge_1 : 1 ≤ Real.sqrt n :=
                        Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
                      nlinarith
          _ = l1norm θ := by field_simp
      simp only [distSq, havg_zero, hdist_emp]
      calc (empiricalNorm n target) ^ 2
          ≤ (l1norm θ) ^ 2 := sq_le_sq' (by nlinarith [empiricalNorm_nonneg n target]) htarget_le
        _ ≤ R ^ 2 := by
            have hl1nn : 0 ≤ l1norm θ :=
              Finset.sum_nonneg (s := Finset.univ) (fun i _ => norm_nonneg (θ i))
            nlinarith [sq_nonneg (l1norm θ), sq_nonneg R]

    -- For k = 1: distSq f₀ ≤ R² ≤ 1 * ε² = ε²
    -- For k > 1: Maurey bound gives distSq f₀ ≤ R²/k ≤ ε²
    by_cases hk1 : k = 1
    · -- k = 1: distSq ≤ R² ≤ ε²
      calc distSq f₀ ≤ distSq (fun _ => none) := hf₀_min _
        _ ≤ R ^ 2 := hdist_none
        _ ≤ k * ε ^ 2 := hk
        _ = ε ^ 2 := by simp [hk1]
    · -- k > 1: Use Maurey variance bound. E[distSq] ≤ R²/k, so min ≤ E ≤ R²/k ≤ ε².
      have hk_pos_real : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
      have hvar_bound : R * l1norm θ ≤ R ^ 2 := by
        calc R * l1norm θ ≤ R * R := mul_le_mul_of_nonneg_left hθ (le_of_lt hR)
          _ = R ^ 2 := by ring
      obtain ⟨f_good, hf_good⟩ := maurey_exists_good_sample x θ hR hθ hcol hn k hkpos
      -- hf_good : dist (maureyAvg x R k f_good) target ^ 2 ≤ R * l1norm θ / k
      -- Note: distSq f_good = (dist (maureyAvg x R k f_good) target)^2 by definition
      have hdistSq_good : distSq f_good ≤ R * l1norm θ / k := hf_good
      calc distSq f₀
          ≤ distSq f_good := hf₀_min f_good
        _ ≤ R * l1norm θ / k := hdistSq_good
        _ ≤ R ^ 2 / k := by
            apply div_le_div_of_nonneg_right _ (le_of_lt (Nat.cast_pos.mpr hkpos))
            calc R * l1norm θ ≤ R * R := mul_le_mul_of_nonneg_left hθ (le_of_lt hR)
              _ = R ^ 2 := by ring
        _ ≤ ε ^ 2 := hRsq_k_bound

  use f₀
  have hnonneg : 0 ≤ dist (maureyAvg x R k f₀) target := dist_nonneg
  have hε_nonneg : 0 ≤ ε := le_of_lt hε
  nlinarith [sq_nonneg (dist (maureyAvg x R k f₀) target), sq_nonneg ε, hdistSq_bound]
end LeastSquares

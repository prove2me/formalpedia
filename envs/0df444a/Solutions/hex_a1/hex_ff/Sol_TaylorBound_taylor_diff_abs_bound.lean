-- Prove2me | solution 1 for TaylorBound.taylor_diff_abs_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:22:28.810367+00:00
-- url     : https://prove2.me/submissions/b0af7ef9-fb23-4e75-8a86-49597913f07a

import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Theorems.hex_f0.hex_b8.Thm_TaylorBound_aPlusProd_sub_aMinusProd
import Theorems.hex_ad.hex_39.Thm_TaylorBound_secondDerivBound_nonneg
import Theorems.hex_96.hex_2e.Thm_TaylorBound_secondDerivBound_spec
import Theorems.hex_b8.hex_92.Thm_TaylorBound_differentiable_of_contDiff2
import Theorems.hex_27.hex_fd.Thm_TaylorBound_deriv_differentiable_of_contDiff2
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous


set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function
open scoped ENNReal Topology
open TaylorBound
open EfronSteinApp RademacherApprox
variable (n : ℕ) [NeZero n]
namespace TaylorBound
theorem _root_.solution {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f)
    (x : RademacherSpace n) (hx : x 0 = 1 ∨ x 0 = -1) :
    |f (aPlusProd n 0 x) - f (aMinusProd n 0 x)| ≤
    2 / Real.sqrt n * |deriv f (rademacherSumProd n x)| +
    4 * secondDerivBound f hf / n := by
  let S := rademacherSumProd n x
  let aplus := aPlusProd n 0 x
  let aminus := aMinusProd n 0 x
  let K := secondDerivBound f hf
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_sq : (Real.sqrt n)^2 = n := Real.sq_sqrt (le_of_lt hn_pos)

  -- The difference a⁺ - a⁻ = 2/√n is constant
  have hdiff : aplus - aminus = 2 / Real.sqrt n := aPlusProd_sub_aMinusProd n x

  -- Use Mean Value Theorem: f(aplus) - f(aminus) = f'(ξ)(aplus - aminus) for some ξ
  have hdiff_f := differentiable_of_contDiff2 hf.1
  by_cases heq : aplus = aminus
  · -- aplus = aminus case: contradiction, since aplus - aminus = 2/√n > 0
    exfalso
    have hpos : (2 : ℝ) / Real.sqrt n > 0 := div_pos (by norm_num) hsqrt_pos
    rw [heq, sub_self] at hdiff
    linarith
  · -- aplus ≠ aminus case
    -- Use Mean Value Theorem: f(aplus) - f(aminus) = f'(ξ)(aplus - aminus) for some ξ
    -- For simplicity, we show aplus > aminus (since aplus - aminus = 2/√n > 0)
    have hlt_correct : aminus < aplus := by
      have hpos : (2 : ℝ) / Real.sqrt n > 0 := div_pos (by norm_num) hsqrt_pos
      linarith [hdiff]
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope f hlt_correct
      hdiff_f.continuous.continuousOn (hdiff_f.differentiableOn.mono Ioo_subset_Icc_self)
    -- f(aplus) - f(aminus) = f'(ξ) * (aplus - aminus)
    have heq_diff : f aplus - f aminus = deriv f ξ * (aplus - aminus) := by
      have hne : aplus - aminus ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt_correct)
      field_simp at hξ_eq ⊢
      linarith

    -- Now bound |f'(ξ) - f'(S)| using f''
    have hmvt_deriv : |deriv f ξ - deriv f S| ≤ K * |ξ - S| := by
      by_cases hξS : ξ = S
      · simp [hξS]
      · -- Use MVT: need to handle S < ξ or ξ < S
        rcases Ne.lt_or_gt hξS with hlt | hlt
        · -- ξ < S case
          obtain ⟨η, hη_mem, hη_eq⟩ := exists_deriv_eq_slope (deriv f) hlt
            (deriv_differentiable_of_contDiff2 hf.1).continuous.continuousOn
            ((deriv_differentiable_of_contDiff2 hf.1).differentiableOn.mono Ioo_subset_Icc_self)
          calc |deriv f ξ - deriv f S|
              = |deriv f S - deriv f ξ| := abs_sub_comm _ _
            _ = |deriv (deriv f) η * (S - ξ)| := by
                have hne : S - ξ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
                rw [hη_eq]; field_simp
            _ = |deriv (deriv f) η| * |S - ξ| := abs_mul _ _
            _ ≤ K * |S - ξ| := by
                apply mul_le_mul_of_nonneg_right (secondDerivBound_spec hf η) (abs_nonneg _)
            _ = K * |ξ - S| := by rw [abs_sub_comm]
        · -- S < ξ case
          obtain ⟨η, hη_mem, hη_eq⟩ := exists_deriv_eq_slope (deriv f) hlt
            (deriv_differentiable_of_contDiff2 hf.1).continuous.continuousOn
            ((deriv_differentiable_of_contDiff2 hf.1).differentiableOn.mono Ioo_subset_Icc_self)
          calc |deriv f ξ - deriv f S|
              = |deriv (deriv f) η * (ξ - S)| := by
                  have hne : ξ - S ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
                  rw [hη_eq]; field_simp
            _ = |deriv (deriv f) η| * |ξ - S| := abs_mul _ _
            _ ≤ K * |ξ - S| := by
                apply mul_le_mul_of_nonneg_right (secondDerivBound_spec hf η) (abs_nonneg _)

    -- Bound |ξ - S|: ξ is between aminus and aplus, so |ξ - S| ≤ max|aplus - S|, |aminus - S|
    have hξ_bound : |ξ - S| ≤ 2 / Real.sqrt n := by
      -- ξ ∈ Ioo aminus aplus means aminus < ξ < aplus
      -- In both cases, |ξ - S| ≤ 2/√n
      rcases hx with hpos | hneg
      · -- x 0 = 1: aplus = S, aminus = S - 2/√n
        have haplus_eq : aplus = S := by
          simp only [aplus, S, aPlusProd, rademacherSumProd, hpos]
          ring
        have haminus_eq : aminus = S - 2 / Real.sqrt n := by
          simp only [aminus, S, aMinusProd, rademacherSumProd, hpos]
          ring
        -- Rewrite hξ_mem using the equalities
        rw [haplus_eq, haminus_eq] at hξ_mem
        -- Now hξ_mem : ξ ∈ Ioo (S - 2/√n) S, so S - 2/√n < ξ < S
        have h1 : S - ξ > 0 := sub_pos.mpr hξ_mem.2
        have h2 : S - ξ < 2 / Real.sqrt n := by linarith [hξ_mem.1]
        calc |ξ - S| = |-(S - ξ)| := by ring_nf
          _ = S - ξ := by rw [abs_neg, abs_of_pos h1]
          _ ≤ 2 / Real.sqrt n := le_of_lt h2
      · -- x 0 = -1: aplus = S + 2/√n, aminus = S
        have haplus_eq : aplus = S + 2 / Real.sqrt n := by
          simp only [aplus, S, aPlusProd, rademacherSumProd, hneg]
          ring
        have haminus_eq : aminus = S := by
          simp only [aminus, S, aMinusProd, rademacherSumProd, hneg]
          ring
        rw [haplus_eq, haminus_eq] at hξ_mem
        -- Now hξ_mem : ξ ∈ Ioo S (S + 2/√n), so S < ξ < S + 2/√n
        have h1 : ξ - S > 0 := sub_pos.mpr hξ_mem.1
        have h2 : ξ - S < 2 / Real.sqrt n := by linarith [hξ_mem.2]
        calc |ξ - S| = ξ - S := abs_of_pos h1
          _ ≤ 2 / Real.sqrt n := le_of_lt h2

    -- Now put it together
    have habs_add : |deriv f ξ - deriv f S + deriv f S| ≤ |deriv f ξ - deriv f S| + |deriv f S| :=
      abs_add_le _ _
    have h2pos : (0 : ℝ) ≤ 2 / Real.sqrt n := div_nonneg (by norm_num) (le_of_lt hsqrt_pos)
    have hK_nonneg := secondDerivBound_nonneg hf
    have hKξ_bound : K * |ξ - S| ≤ K * (2 / Real.sqrt n) :=
      mul_le_mul_of_nonneg_left hξ_bound hK_nonneg
    calc |f aplus - f aminus|
        = |deriv f ξ * (aplus - aminus)| := by rw [heq_diff]
      _ = |deriv f ξ| * |aplus - aminus| := abs_mul _ _
      _ = |deriv f ξ| * (2 / Real.sqrt n) := by
          rw [hdiff, abs_of_pos (div_pos (by norm_num) hsqrt_pos)]
      _ = |(deriv f ξ - deriv f S) + deriv f S| * (2 / Real.sqrt n) := by ring_nf
      _ ≤ (|deriv f ξ - deriv f S| + |deriv f S|) * (2 / Real.sqrt n) := by
          apply mul_le_mul_of_nonneg_right habs_add h2pos
      _ ≤ (K * |ξ - S| + |deriv f S|) * (2 / Real.sqrt n) := by
          apply mul_le_mul_of_nonneg_right _ h2pos
          linarith [hmvt_deriv]
      _ ≤ (K * (2 / Real.sqrt n) + |deriv f S|) * (2 / Real.sqrt n) := by
          apply mul_le_mul_of_nonneg_right _ h2pos
          linarith [hKξ_bound]
      _ = 2 / Real.sqrt n * |deriv f S| + K * (2 / Real.sqrt n) * (2 / Real.sqrt n) := by ring
      _ = 2 / Real.sqrt n * |deriv f S| + 4 * K / n := by
          congr 1
          field_simp
          rw [hsqrt_sq]
          ring
end TaylorBound

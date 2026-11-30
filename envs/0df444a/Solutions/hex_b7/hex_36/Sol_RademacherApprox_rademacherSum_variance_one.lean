-- Prove2me | solution 1 for RademacherApprox.rademacherSum_variance_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:12:34.016355+00:00
-- url     : https://prove2.me/submissions/426303ed-b3fd-49de-98e2-30996c6b8525

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Notation
import Mathlib.Probability.Moments.Variance
import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Theorems.hex_93.hex_4e.Thm_RademacherApprox_IsRademacher_expectation_zero
import Theorems.hex_67.hex_d4.Thm_RademacherApprox_IsRademacher_second_moment
import Theorems.hex_ff.hex_f0.Thm_RademacherApprox_IndepRademacherSeq_integrable
import Theorems.hex_cc.hex_5f.Thm_RademacherApprox_IndepRademacherSeq_integrable_mul
import Theorems.hex_5c.hex_7f.Thm_RademacherApprox_rademacherSum_expectation_zero

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open RademacherApprox
variable {Ω : Type*} [MeasurableSpace Ω]
variable (Ω : Type*) [MeasurableSpace Ω]
variable {Ω}
variable {P : ProbabilityMeasure Ω}
namespace RademacherApprox
theorem _root_.solution (seq : IndepRademacherSeq Ω P) (n : ℕ) (hn : n ≠ 0) :
    ∫ ω, (rademacherSum seq.ε n ω) ^ 2 ∂(↑P) - (∫ ω, rademacherSum seq.ε n ω ∂(↑P)) ^ 2 = 1 := by
  rw [rademacherSum_expectation_zero seq n]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  -- Need to show E[S_n^2] = 1
  unfold rademacherSum
  simp only [mul_pow, inv_pow]
  -- (√n ^ 2)⁻¹ = n⁻¹ when n ≥ 0
  have hsqrt : (√(n : ℝ)) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  rw [hsqrt]
  rw [integral_const_mul]
  -- Goal: (n : ℝ)⁻¹ * E[(∑ i, ε_i)^2] = 1
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [inv_mul_eq_one₀ hn']
  -- Goal: E[(∑ i, ε_i)^2] = n
  -- Use sq to express power 2, then expand as double sum
  simp only [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum Finset.univ]
  · -- Split into diagonal (i=j) and off-diagonal (i≠j) terms
    -- Off-diagonal terms vanish by independence
    have h_diag : ∀ i : Fin n, ∫ ω, (seq.ε i ω) * (seq.ε i ω) ∂(↑P) = 1 := by
      intro i
      simp_rw [← sq]
      exact (seq.isRademacher i).second_moment (seq.measurable i)
    have h_off : ∀ i j : Fin n, i ≠ j → ∫ ω, (seq.ε i ω) * (seq.ε j ω) ∂(↑P) = 0 := by
      intro i j hij
      have hij' : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
      have hindep : IndepFun (seq.ε i) (seq.ε j) (↑P) := seq.indep.indepFun hij'
      have := hindep.integral_fun_mul_eq_mul_integral
        (seq.integrable i).aestronglyMeasurable (seq.integrable j).aestronglyMeasurable
      rw [this]
      rw [(seq.isRademacher i).expectation_zero (seq.measurable i),
          (seq.isRademacher j).expectation_zero (seq.measurable j)]
      ring
    -- Sum over all pairs: ∑ᵢ ∑ⱼ ε_i * ε_j = ∑ᵢ ε_i² + ∑ᵢ ∑ⱼ≠ᵢ ε_i * ε_j
    -- Compute ∑ᵢ ∫ (∑ⱼ ε_i * ε_j)
    have h_sum : ∑ i : Fin n, ∫ ω, ∑ j : Fin n, seq.ε i ω * seq.ε j ω ∂(↑P) = n := by
      calc ∑ i : Fin n, ∫ ω, ∑ j : Fin n, seq.ε i ω * seq.ε j ω ∂(↑P)
          = ∑ i : Fin n, ∑ j : Fin n, ∫ ω, seq.ε i ω * seq.ε j ω ∂(↑P) := by
              congr 1
              ext i
              rw [integral_finsetSum Finset.univ]
              intro j _
              exact seq.integrable_mul i j
        _ = ∑ i : Fin n, (∫ ω, seq.ε i ω * seq.ε i ω ∂(↑P) +
              ∑ j ∈ Finset.univ.filter (· ≠ i), ∫ ω, seq.ε i ω * seq.ε j ω ∂(↑P)) := by
              congr 1
              ext i
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
              congr 1
              apply Finset.sum_congr
              · ext j; simp [Finset.mem_erase, Finset.mem_filter]
              · intros; rfl
        _ = ∑ i : Fin n, (1 + ∑ j ∈ Finset.univ.filter (· ≠ i), 0) := by
              congr 1
              ext i
              congr 1
              · exact h_diag i
              · apply Finset.sum_congr rfl
                intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact h_off i j (Ne.symm hj)
        _ = ∑ _i : Fin n, 1 := by simp
        _ = n := by simp
    exact h_sum.symm
  · intro i _
    apply integrable_finsetSum Finset.univ
    intro j _
    exact seq.integrable_mul i j
end RademacherApprox

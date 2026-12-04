-- Prove2me | solution 1 for LefebvreVariations.hoeffding_binomial_le_ten
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T07:32:42.898077+00:00
-- url     : https://prove2.me/submissions/77164f6f-5d3a-476d-a50b-5bbf31855f9c

import Mathlib
open MeasureTheory ProbabilityTheory

set_option autoImplicit false

private lemma hoeffding_bern (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) :
    p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (-(s * p)) ≤ Real.exp (s ^ 2 / 8) := by
  let μ : Measure ℝ := ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal (1 - p) • Measure.dirac 0
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp0 (by linarith)]
    simp
  have hint : ∀ f : ℝ → ℝ, Integrable f μ := by
    intro f
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have hI : ∀ f : ℝ → ℝ, ∫ x, f x ∂μ = p * f 1 + (1 - p) * f 0 := by
    intro f
    simp only [μ]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
    rw [integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (by linarith)]
    simp
  let X : ℝ → ℝ := fun x => (if x = 1 then (1 : ℝ) else 0) - p
  have hX : AEMeasurable X μ :=
    ((Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const).sub_const _).aemeasurable
  have hb : ∀ᵐ x ∂μ, X x ∈ Set.Icc (-p) (1 - p) := by
    refine Filter.Eventually.of_forall (fun x => ?_)
    simp only [X, Set.mem_Icc]
    split_ifs <;> constructor <;> linarith
  have hc : μ[X] = 0 := by
    rw [hI]; simp [X]; ring
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hX hb hc).mgf_le s
  rw [mgf, hI] at h
  simp only [X, if_true, show (0:ℝ) ≠ 1 by norm_num, if_false] at h
  convert h using 2
  · ring_nf
  · rw [show (1:ℝ) - p - -p = 1 by ring, nnnorm_one]; push_cast; ring

private lemma binom_mgf (n : ℕ) (p s : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
        Real.exp (s * ((k : ℝ) - n * p)) =
      (p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (-(s * p))) ^ n := by
  rw [add_pow]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have : Real.exp (s * ((k : ℝ) - n * p)) =
      Real.exp (k * (s * (1 - p))) * Real.exp (((n - k : ℕ) : ℝ) * -(s * p)) := by
    rw [← Real.exp_add, Nat.cast_sub hkn]; ring_nf
  rw [this]; ring

theorem solution (n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 10) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => t < |(k : ℝ) / n - p|),
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) < 2 * Real.exp (-2 * n * t ^ 2) := by
  set A := (Finset.range (n + 1)).filter (fun k : ℕ => t < |(k : ℝ) / n - p|) with hA
  set w : ℕ → ℝ := fun k => (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) with hw
  set l : ℝ := 4 * t with hl
  set h : ℕ → ℝ := fun k => Real.exp (l * ((k : ℝ) - n * p) - l * n * t) +
    Real.exp ((-l) * ((k : ℝ) - n * p) - l * n * t) with hh
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hw0 : ∀ k, 0 ≤ w k := fun k => by
    simp only [hw]; have : 0 ≤ 1 - p := by linarith
    positivity
  have hl0 : 0 ≤ l := by rw [hl]; linarith
  -- on `A`, the weight `h` exceeds 1
  have hhA : ∀ k ∈ A, 1 < h k := by
    intro k hk
    rw [hA, Finset.mem_filter] at hk
    have h1 : (k : ℝ) / n - p = ((k : ℝ) - n * p) / n := by field_simp
    rw [h1, abs_div, abs_of_pos hnpos, lt_div_iff₀ hnpos] at hk
    simp only [hh]
    rcases le_or_gt 0 ((k : ℝ) - n * p) with hd | hd
    · rw [abs_of_nonneg hd] at hk
      have : 1 ≤ Real.exp (l * ((k : ℝ) - n * p) - l * n * t) := by
        apply Real.one_le_exp; nlinarith
      have := Real.exp_pos ((-l) * ((k : ℝ) - n * p) - l * n * t)
      linarith
    · rw [abs_of_neg hd] at hk
      have : 1 ≤ Real.exp ((-l) * ((k : ℝ) - n * p) - l * n * t) := by
        apply Real.one_le_exp; nlinarith
      have := Real.exp_pos (l * ((k : ℝ) - n * p) - l * n * t)
      linarith
  have hh0 : ∀ k, 0 ≤ h k := fun k => by simp only [hh]; positivity
  -- Chernoff + Hoeffding bound on the full sum
  have hfull : ∑ k ∈ Finset.range (n + 1), w k * h k ≤ 2 * Real.exp (-2 * n * t ^ 2) := by
    have e1 : ∀ k : ℕ, w k * h k = Real.exp (-(l * n * t)) *
        (w k * Real.exp (l * ((k : ℝ) - n * p)) + w k * Real.exp ((-l) * ((k : ℝ) - n * p))) := by
      intro k
      simp only [hh, sub_eq_add_neg, Real.exp_add]; ring
    simp_rw [e1]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [hw]
    rw [binom_mgf, binom_mgf]
    have q0 : 0 ≤ 1 - p := by linarith
    have b1 := hoeffding_bern p hp0 hp1 l
    have b2 := hoeffding_bern p hp0 hp1 (-l)
    have c1 := pow_le_pow_left₀ (by positivity) b1 n
    have c2 := pow_le_pow_left₀ (by positivity) b2 n
    calc Real.exp (-(l * n * t)) * ((p * Real.exp (l * (1 - p)) + (1 - p) * Real.exp (-(l * p))) ^ n
          + (p * Real.exp (-l * (1 - p)) + (1 - p) * Real.exp (-(-l * p))) ^ n)
        ≤ Real.exp (-(l * n * t)) * (Real.exp (l ^ 2 / 8) ^ n + Real.exp ((-l) ^ 2 / 8) ^ n) := by
          gcongr
      _ = 2 * Real.exp (-2 * n * t ^ 2) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, hl, neg_sq, ← two_mul, mul_left_comm, ← Real.exp_add]
          congr 2; ring
  by_cases hz : ∑ k ∈ A, w k = 0
  · simp only [hw] at hz
    rw [hz]; positivity
  · obtain ⟨k, hkA, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    have hlt : ∑ k ∈ A, w k < ∑ k ∈ A, w k * h k := by
      apply Finset.sum_lt_sum
      · intro i hi; exact le_mul_of_one_le_right (hw0 i) (hhA i hi).le
      · exact ⟨k, hkA, lt_mul_of_one_lt_right (lt_of_le_of_ne (hw0 k) (Ne.symm hk)) (hhA k hkA)⟩
    have hsub : ∑ k ∈ A, w k * h k ≤ ∑ k ∈ Finset.range (n + 1), w k * h k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => mul_nonneg (hw0 i) (hh0 i))
    exact lt_of_lt_of_le hlt (le_trans hsub hfull)

-- Prove2me | solution 1 for GaussProcSparsify.Optimal.Euler.lse_second_order
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:37:30.301113+00:00
-- url     : https://prove2.me/submissions/29f5cc11-58ab-4663-8abc-832ec324e001

import Mathlib
import Definitions.hex_b5.hex_ec.Def_GaussProcSparsify_Optimal_Euler

open MeasureTheory ProbabilityTheory
open GaussProcSparsify.Optimal GaussProcSparsify.Optimal.Euler
theorem F1_hoeffding_sum {ι : Type} [Fintype ι] [Nonempty ι] (ω : ι → ℝ) (hω0 : ∀ i, 0 ≤ ω i)
    (hω1 : ∑ i, ω i = 1) (z : ι → ℝ) :
    ∑ i, ω i * Real.exp (z i - ∑ j, ω j * z j) ≤ Real.exp ((∑ i, z i ^ 2) / 2) := by
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  set p : PMF ι := PMF.ofFintype (fun i => ENNReal.ofReal (ω i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hω0 i), hω1, ENNReal.ofReal_one]) with hp
  have hpa : ∀ i, (p i).toReal = ω i := fun i => by
    rw [hp, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hω0 i)]
  set zbar := ∑ j, ω j * z j
  set R := Real.sqrt (∑ i, z i ^ 2)
  have hzR : ∀ i, |z i| ≤ R := fun i => Real.abs_le_sqrt
    (Finset.single_le_sum (f := fun i => z i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i))
  have hR2 : R ^ 2 = ∑ i, z i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  let X : ι → ℝ := fun i => z i - zbar
  have hm : AEMeasurable X p.toMeasure := (measurable_of_countable X).aemeasurable
  have hb : ∀ᵐ i ∂p.toMeasure, X i ∈ Set.Icc (-R - zbar) (R - zbar) := by
    refine ae_of_all _ fun i => ?_
    have := abs_le.1 (hzR i)
    exact ⟨by simp only [X]; linarith, by simp only [X]; linarith⟩
  have hc : p.toMeasure[X] = 0 := by
    rw [PMF.integral_eq_sum]
    simp only [hpa, smul_eq_mul, X, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hω1, one_mul]
    simp [zbar]
  have h := ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero hm hb hc one_pos
  rw [mgf, PMF.integral_eq_sum] at h
  simp only [hpa, smul_eq_mul, one_mul, X] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  have : ‖R - zbar - (-R - zbar)‖ = 2 * R := by
    rw [Real.norm_eq_abs]
    have hR0 : 0 ≤ R := Real.sqrt_nonneg _
    rw [show R - zbar - (-R - zbar) = 2 * R by ring, abs_of_nonneg (by linarith)]
  push_cast
  rw [this, ← hR2]; ring

theorem solution {ι : Type} [Fintype ι] [Nonempty ι]
    (β : ℝ) (hβ : 0 < β) (x y : ι → ℝ) :
    (∑ i, Real.exp (β * x i) / (∑ r, Real.exp (β * x r)) * y i) ≤
        lse β (fun i => x i + y i) - lse β x ∧
      lse β (fun i => x i + y i) - lse β x ≤
        (∑ i, Real.exp (β * x i) / (∑ r, Real.exp (β * x r)) * y i) + β / 2 * ∑ i, y i ^ 2 := by
  set S := ∑ r, Real.exp (β * x r) with hS
  have hSpos : 0 < S := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  set ω : ι → ℝ := fun i => Real.exp (β * x i) / S with hωdef
  have hω0 : ∀ i, 0 ≤ ω i := fun i => div_nonneg (Real.exp_pos _).le hSpos.le
  have hω1 : ∑ i, ω i = 1 := by
    simp only [ω, ← Finset.sum_div]; exact div_self hSpos.ne'
  set Q := ∑ i, ω i * Real.exp (β * y i) with hQ
  have hsum : ∑ i, Real.exp (β * (x i + y i)) = S * Q := by
    rw [hQ, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ω, mul_add, Real.exp_add]; field_simp
  have hQpos : 0 < Q := by
    rw [← mul_lt_mul_iff_right₀ hSpos, mul_zero, ← hsum]
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hdiff : lse β (fun i => x i + y i) - lse β x = Real.log Q / β := by
    unfold lse; rw [hsum, Real.log_mul hSpos.ne' hQpos.ne']; ring
  set ybar := ∑ i, ω i * y i with hybar
  have hybar' : (∑ i, Real.exp (β * x i) / S * y i) = ybar := rfl
  rw [hdiff]
  constructor
  · rw [le_div_iff₀ hβ]
    have hJ := ConvexOn.map_sum_le convexOn_exp (t := Finset.univ) (w := ω) (p := fun i => β * y i)
      (fun i _ => hω0 i) hω1 (fun i _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hJ
    have h2 : Real.exp (ybar * β) ≤ Q := by
      have e : ybar * β = ∑ x, ω x * (β * y x) := by
        rw [hybar, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [e]; exact hJ
    have := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at this
  · have hH := F1_hoeffding_sum ω hω0 hω1 (fun i => β * y i)
    have hz : ∑ j, ω j * (β * y j) = β * ybar := by
      rw [hybar, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hz] at hH
    have hQeq : Q = Real.exp (β * ybar) * ∑ i, ω i * Real.exp (β * y i - β * ybar) := by
      rw [hQ, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.exp_sub]; field_simp
    have h2 : Q ≤ Real.exp (β * ybar) * Real.exp ((∑ i, (β * y i) ^ 2) / 2) := by
      rw [hQeq]; exact mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le
    rw [← Real.exp_add] at h2
    have := Real.log_le_log hQpos h2
    rw [Real.log_exp] at this
    have hsq : ∑ i, (β * y i) ^ 2 = β ^ 2 * ∑ i, y i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsq] at this
    rw [div_le_iff₀ hβ]
    have e : (ybar + β / 2 * ∑ i, y i ^ 2) * β = β * ybar + β ^ 2 * (∑ i, y i ^ 2) / 2 := by ring
    rw [e]; exact this

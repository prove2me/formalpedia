-- Prove2me | solution 1 for GMCPBandit.Regret.indep_unit_sum_tails
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:59:44.796503+00:00
-- url     : https://prove2.me/submissions/41d8ed88-1489-4ca9-ac5c-169b36a819a3

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma bt_exp_neg_le (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : Real.exp (-y) ≤ 1 - 3 / 5 * y := by
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by linarith : (0 : ℝ) ≤ 1 - y) hy0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, Real.exp_zero] at hc
  have he : Real.exp (-1) < 2 / 5 := by
    rw [Real.exp_neg]
    have := Real.exp_one_gt_d9
    rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  nlinarith

private lemma bt_exp_le (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : Real.exp y ≤ 1 + 2 * y := by
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by linarith : (0 : ℝ) ≤ 1 - y) hy0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hc
  have he := Real.exp_one_lt_d9
  nlinarith

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ι : Type*} (Y : ι → Ω → ℝ) (hind : iIndepFun Y P)
    (hmeas : ∀ i, Measurable (Y i)) (h01 : ∀ i ω, 0 ≤ Y i ω ∧ Y i ω ≤ 1) (S : Finset ι) :
    (∀ m : ℝ, m ≤ ∑ i ∈ S, ∫ ω, Y i ω ∂P →
      P.real {ω | ∑ i ∈ S, Y i ω ≤ m / 2} ≤ Real.exp (-(m / 10))) ∧
    (∀ m a : ℝ, ∑ i ∈ S, ∫ ω, Y i ω ∂P ≤ m →
      P.real {ω | a ≤ ∑ i ∈ S, Y i ω} ≤ Real.exp (2 * m - a)) := by
  have hint : ∀ i, Integrable (Y i) P := fun i =>
    Integrable.of_bound (hmeas i).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h01 i ω])
  have hsumfun : ∀ ω, (∑ i ∈ S, Y i) ω = ∑ i ∈ S, Y i ω := fun ω => Finset.sum_apply _ _ _
  have hSm : Measurable (fun ω => ∑ i ∈ S, Y i ω) := Finset.measurable_sum _ fun i _ => hmeas i
  have hexpint : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * ∑ i ∈ S, Y i ω)) P := by
    intro t
    refine Integrable.of_bound ((Real.measurable_exp.comp (hSm.const_mul t)).aestronglyMeasurable)
      (Real.exp (|t| * S.card)) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
    calc |∑ i ∈ S, Y i ω| ≤ ∑ i ∈ S, |Y i ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          rw [abs_of_nonneg (h01 i ω).1]; exact (h01 i ω).2
      _ = S.card := by simp
  have hmgf : ∀ t : ℝ, ∫ ω, Real.exp (t * ∑ i ∈ S, Y i ω) ∂P = ∏ i ∈ S, mgf (Y i) P t := by
    intro t
    rw [← hind.mgf_sum hmeas S]
    simp only [mgf, hsumfun]
  constructor
  · intro m hm
    have hfac : ∀ i, mgf (Y i) P (-1) ≤ Real.exp (-(3 / 5 * ∫ ω, Y i ω ∂P)) := by
      intro i
      have h1 : mgf (Y i) P (-1) ≤ ∫ ω, (1 - 3 / 5 * Y i ω) ∂P := by
        refine integral_mono ?_ ((integrable_const 1).sub ((hint i).const_mul _)) fun ω => ?_
        · exact Integrable.of_bound ((Real.measurable_exp.comp ((hmeas i).const_mul _)).aestronglyMeasurable)
            1 (Filter.Eventually.of_forall fun ω => by
              rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_one_mul]
              exact Real.exp_le_one_iff.mpr (by linarith [h01 i ω]))
        · simp only [neg_one_mul]; exact bt_exp_neg_le _ (h01 i ω).1 (h01 i ω).2
      rw [integral_sub (integrable_const 1) ((hint i).const_mul _), integral_const,
        integral_const_mul] at h1
      simp only [probReal_univ, smul_eq_mul, mul_one] at h1
      refine h1.trans ?_
      have := Real.add_one_le_exp (-(3 / 5 * ∫ ω, Y i ω ∂P))
      linarith
    have hprod : ∫ ω, Real.exp ((-1) * ∑ i ∈ S, Y i ω) ∂P ≤ Real.exp (-(3 / 5 * m)) := by
      rw [hmgf]
      calc ∏ i ∈ S, mgf (Y i) P (-1) ≤ ∏ i ∈ S, Real.exp (-(3 / 5 * ∫ ω, Y i ω ∂P)) :=
            Finset.prod_le_prod (fun i _ => mgf_nonneg) fun i _ => hfac i
        _ = Real.exp (-(3 / 5 * ∑ i ∈ S, ∫ ω, Y i ω ∂P)) := by
            rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        _ ≤ Real.exp (-(3 / 5 * m)) := Real.exp_le_exp.mpr (by linarith)
    have hmark := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω => (Real.exp_pos ((-1) * ∑ i ∈ S, Y i ω)).le)
      (hexpint (-1)) (Real.exp (-(m / 2)))
    have hsub : {ω | ∑ i ∈ S, Y i ω ≤ m / 2} ⊆
        {ω | Real.exp (-(m / 2)) ≤ Real.exp ((-1) * ∑ i ∈ S, Y i ω)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact Real.exp_le_exp.mpr (by linarith)
    have hP := measureReal_mono (μ := P) hsub
    have hpos := Real.exp_pos (-(m / 2))
    have key : Real.exp (-(m / 2)) * P.real {ω | ∑ i ∈ S, Y i ω ≤ m / 2} ≤
        Real.exp (-(3 / 5 * m)) :=
      (mul_le_mul_of_nonneg_left hP hpos.le).trans (hmark.trans hprod)
    rw [show -(m / 10) = -(3 / 5 * m) - -(m / 2) by ring, Real.exp_sub, le_div_iff₀ hpos]
    linarith
  · intro m a hm
    have hfac : ∀ i, mgf (Y i) P 1 ≤ Real.exp (2 * ∫ ω, Y i ω ∂P) := by
      intro i
      have h1 : mgf (Y i) P 1 ≤ ∫ ω, (1 + 2 * Y i ω) ∂P := by
        refine integral_mono ?_ ((integrable_const 1).add ((hint i).const_mul _)) fun ω => ?_
        · exact Integrable.of_bound ((Real.measurable_exp.comp ((hmeas i).const_mul _)).aestronglyMeasurable)
            (Real.exp 1) (Filter.Eventually.of_forall fun ω => by
              rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
              exact Real.exp_le_exp.mpr (h01 i ω).2)
        · simp only [one_mul]; exact bt_exp_le _ (h01 i ω).1 (h01 i ω).2
      rw [integral_add (integrable_const 1) ((hint i).const_mul _), integral_const,
        integral_const_mul] at h1
      simp only [probReal_univ, smul_eq_mul, mul_one] at h1
      refine h1.trans ?_
      have := Real.add_one_le_exp (2 * ∫ ω, Y i ω ∂P)
      linarith
    have hprod : ∫ ω, Real.exp (1 * ∑ i ∈ S, Y i ω) ∂P ≤ Real.exp (2 * m) := by
      rw [hmgf]
      calc ∏ i ∈ S, mgf (Y i) P 1 ≤ ∏ i ∈ S, Real.exp (2 * ∫ ω, Y i ω ∂P) :=
            Finset.prod_le_prod (fun i _ => mgf_nonneg) fun i _ => hfac i
        _ = Real.exp (2 * ∑ i ∈ S, ∫ ω, Y i ω ∂P) := by
            rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum]
        _ ≤ Real.exp (2 * m) := Real.exp_le_exp.mpr (by linarith)
    have hmark := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω => (Real.exp_pos (1 * ∑ i ∈ S, Y i ω)).le)
      (hexpint 1) (Real.exp a)
    have hsub : {ω | a ≤ ∑ i ∈ S, Y i ω} ⊆ {ω | Real.exp a ≤ Real.exp (1 * ∑ i ∈ S, Y i ω)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact Real.exp_le_exp.mpr (by linarith)
    have hP := measureReal_mono (μ := P) hsub
    have hpos := Real.exp_pos a
    have key : Real.exp a * P.real {ω | a ≤ ∑ i ∈ S, Y i ω} ≤ Real.exp (2 * m) :=
      (mul_le_mul_of_nonneg_left hP hpos.le).trans (hmark.trans hprod)
    rw [Real.exp_sub, le_div_iff₀ hpos]
    linarith


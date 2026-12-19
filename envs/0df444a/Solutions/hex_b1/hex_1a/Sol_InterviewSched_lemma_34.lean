-- Prove2me | solution 1 for InterviewSched.lemma_34
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:51:26.263211+00:00
-- url     : https://prove2.me/submissions/e9618aed-7593-4421-92dc-43f88b680dff

import Mathlib

open Classical MeasureTheory
open scoped ENNReal

open ProbabilityTheory

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (q : ℕ) (hq : 0 < q) (X : Fin q → Ω → ℝ)
    (hmeas : ∀ i, Measurable (X i)) (hind : ProbabilityTheory.iIndepFun X P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) (s : ℝ) (hs : 0 ≤ s)
    (hsM : s ≤ ∫ ω, (∑ i, X i ω) ∂P) :
    1 - Real.exp ((-(∫ ω, (∑ i, X i ω) ∂P) + 2 * s) / 2) ≤
      (P {ω | s < ∑ i, X i ω}).toReal := by
  have hx : ∀ i, Integrable (X i) P := by
    intro i
    refine Integrable.of_bound (hmeas i).aestronglyMeasurable 1 ?_
    filter_upwards [h01 i] with w hw
    rcases hw with h | h <;> simp [h]
  have hi : ∀ i, Integrable (fun w => Real.exp (-1 * X i w)) P := by
    intro i
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [h01 i] with w hw
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    rcases hw with h | h <;> simp [h]
  have hmgf (i : Fin q) : mgf (X i) P (-1) ≤ Real.exp ((-1 / 2) * ∫ w, X i w ∂P) := by
    calc
      _ ≤ ∫ w, ((-1 / 2) * X i w + 1) ∂P := by
        apply integral_mono_ae (hi i) (((hx i).const_mul _).add (integrable_const _))
        filter_upwards [h01 i] with w hw
        rcases hw with h | h
        · simp [h]
        · simp only [Pi.add_apply, h, mul_one, Real.exp_neg]
          have hb : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
          calc
            _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hb
            _ = _ := by norm_num
      _ ≤ _ := by
        rw [integral_add ((hx i).const_mul _) (integrable_const _), integral_const_mul]
        simpa using Real.add_one_le_exp ((-1 / 2) * ∫ w, X i w ∂P)
  let Y := ∑ i, X i
  have hm : Measurable Y := by unfold Y; fun_prop
  have hint : Integrable (fun w => Real.exp (-1 * Y w)) P := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [ae_all_iff.mpr h01] with w hw
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have hy : 0 ≤ Y w := by
      simp only [Y, Finset.sum_apply]
      apply Finset.sum_nonneg
      intro i _
      rcases hw i with h | h <;> simp [h]
    linarith
  have htail := measure_le_le_exp_mul_mgf s (show (-1 : ℝ) ≤ 0 by norm_num) hint
  have hprod : mgf Y P (-1) ≤ Real.exp ((-1 / 2) * ∫ w, Y w ∂P) := by
    unfold Y
    rw [hind.mgf_sum hmeas]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => hx i), Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_le_prod (fun _ _ => mgf_nonneg) fun i _ => hmgf i
  have hb := htail.trans (mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le)
  rw [← Real.exp_add, show -(-1 : ℝ) * s + -1 / 2 * (∫ w, Y w ∂P) =
    (-(∫ w, Y w ∂P) + 2 * s) / 2 by ring] at hb
  have hcomp := probReal_compl_eq_one_sub (μ := P) (measurableSet_le hm (measurable_const (a := s)))
  rw [show {w | Y w ≤ s}ᶜ = {w | s < Y w} by ext; simp] at hcomp
  have result := (sub_le_sub_left hb 1).trans_eq hcomp.symm
  simpa only [Y, Finset.sum_apply, Measure.real] using result

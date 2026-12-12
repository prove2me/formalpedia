-- Prove2me | solution 1 for HighOrderDD.eq_22
-- status  : ACCEPTED   (prove)
-- author  : @M3
-- created : 2026-12-12T15:33:06.230668+00:00
-- url     : https://prove2.me/submissions/10ada4ba-60b8-4078-bb86-06a1c7a22108

import Mathlib
import Definitions.hex_e7.hex_98.Def_HighOrderDD_Magnus
set_option autoImplicit false
open MeasureTheory HighOrderDD

theorem solution {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (J T : ℝ) (hT : 0 < T) (Ht : ℝ → A)
    (hmeas : AEStronglyMeasurable Ht (volume.restrict (Set.Icc (0 : ℝ) T)))
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖Ht t‖ ≤ J) :
    ‖magnusTwo Ht T‖ ≤
        (1 / 2) * ∫ t₁ in (0 : ℝ)..T, ∫ t₂ in (0 : ℝ)..t₁, ‖Ht t₁ * Ht t₂ - Ht t₂ * Ht t₁‖ ∧
      (1 / 2) * (∫ t₁ in (0 : ℝ)..T, ∫ t₂ in (0 : ℝ)..t₁, ‖Ht t₁ * Ht t₂ - Ht t₂ * Ht t₁‖) ≤
        (1 / 2) * J ^ 2 * T ^ 2 := by
  let c := fun x y => Ht x * Ht y - Ht y * Ht x
  let F := fun x => ∫ y in (0 : ℝ)..x, ‖c x y‖
  let μ := volume.restrict (Set.Icc (0 : ℝ) T)
  let D := {p : ℝ × ℝ | p.2 ≤ p.1}
  have md : MeasurableSet D := measurableSet_le measurable_snd measurable_fst
  have a : AEStronglyMeasurable (fun p : ℝ × ℝ => Ht p.1) (μ.prod μ) := hmeas.comp_fst
  have b : AEStronglyMeasurable (fun p : ℝ × ℝ => Ht p.2) (μ.prod μ) := hmeas.comp_snd
  have h : AEStronglyMeasurable (D.indicator (fun p => ‖c p.1 p.2‖)) (μ.prod μ) :=
    ((a.mul b).sub (b.mul a)).norm.indicator md
  have mf : AEStronglyMeasurable F μ := by
    apply h.integral_prod_right'.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have eq : (fun y => D.indicator (fun p => ‖c p.1 p.2‖) (x,y)) =
        (Set.Iic x).indicator (fun y => ‖c x y‖) := by rfl
    rw [eq,integral_indicator measurableSet_Iic]
    unfold F μ
    rw [Measure.restrict_restrict measurableSet_Iic, intervalIntegral.integral_of_le hx.1,
      ← integral_Icc_eq_integral_Ioc]
    have e : Set.Iic x ∩ Set.Icc 0 T = Set.Icc 0 x := by
      ext u
      simp only [Set.mem_inter_iff,Set.mem_Iic,Set.mem_Icc]
      exact ⟨fun z => ⟨z.2.1,z.1⟩, fun z => ⟨z.2,z.1,z.2.trans hx.2⟩⟩
    rw [e]
  have bound (x : ℝ) (hx : x ∈ Set.Icc 0 T) : ‖F x‖ ≤ 2 * J^2 * x := by
    have H : ‖F x‖ ≤ ∫ _ in (0:ℝ)..x, 2 * J^2 := by
      apply intervalIntegral.norm_integral_le_of_norm_le hx.1 _ intervalIntegrable_const
      filter_upwards with y hy
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hy' := hbound y ⟨hy.1.le,hy.2.trans hx.2⟩
      have hx' := hbound x hx
      refine (norm_sub_le _ _).trans ?_
      rw [two_mul,pow_two]
      exact add_le_add ((norm_mul_le _ _).trans (mul_le_mul hx' hy' (norm_nonneg _) ((norm_nonneg _).trans hx')))
        ((norm_mul_le _ _).trans (mul_le_mul hy' hx' (norm_nonneg _) ((norm_nonneg _).trans hy')))
    simpa [intervalIntegral.integral_const, mul_comm, mul_assoc, mul_left_comm] using H
  have fi : IntervalIntegrable F volume 0 T := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hT.le]
    apply IntegrableOn.mono_set _ Set.Ioc_subset_Icc_self
    apply IntegrableOn.of_bound (measure_Icc_lt_top) mf (2 * J^2 * T)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact (bound x hx).trans (mul_le_mul_of_nonneg_left hx.2 (by positivity))
  constructor
  · unfold magnusTwo
    rw [norm_smul]
    norm_num
    apply intervalIntegral.norm_integral_le_of_norm_le hT.le _ fi
    filter_upwards with x hx
    exact intervalIntegral.norm_integral_le_integral_norm hx.1.le
  · have e := intervalIntegral.integral_mono_on hT.le fi
      (show IntervalIntegrable (fun x => 2*J^2*x) volume 0 T from
        (by fun_prop : Continuous (fun x : ℝ => 2*J^2*x)).intervalIntegrable _ _)
      (fun x hx => (le_abs_self _).trans (bound x hx))
    rw [intervalIntegral.integral_const_mul,integral_id] at e
    change 1/2 * (∫ x in (0:ℝ)..T, F x) ≤ _
    linarith

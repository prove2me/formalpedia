-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.volterra_triangle_fubini
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:48:35.901005+00:00
-- url     : https://prove2.me/submissions/b8d3cf87-fc4c-4d63-beb0-77fb9b2daba2

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FunProp

open MeasureTheory Set
set_option autoImplicit false

theorem solution (f g : ℝ → ℝ) (x : ℝ)
    (hx : 0 ≤ x) (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0)) :
    (∫ t in (0 : ℝ)..x, ∫ y in (0 : ℝ)..t, g (t-y) * f y) =
      ∫ y in (0 : ℝ)..x, (∫ t in (0 : ℝ)..(x-y), g t) * f y := by
  let I := Icc (0 : ℝ) x
  let P (t y : ℝ) := g (max 0 (t-y)) * f (max 0 y)
  let F (t y : ℝ) := if y ≤ t then P t y else (0 : ℝ)
  let T : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hfc : Continuous (fun t : ℝ => f (max 0 t)) :=
    hf.comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left 0 t)
  have hgc : Continuous (fun t : ℝ => g (max 0 t)) :=
    hg.comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left 0 t)
  have hP : Continuous (Function.uncurry P) := by
    have H₁ : Continuous (fun p : ℝ × ℝ => g (max 0 (p.1-p.2))) :=
      hgc.comp (by fun_prop)
    have H₂ : Continuous (fun p : ℝ × ℝ => f (max 0 p.2)) := hfc.comp continuous_snd
    exact H₁.mul H₂
  have hIP : IntegrableOn (Function.uncurry P) (I ×ˢ I) (volume.prod volume) :=
    hP.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hT : MeasurableSet T := measurableSet_le measurable_snd measurable_fst
  have hIF : Integrable (Function.uncurry F) ((volume.restrict I).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict]
    change Integrable (T.indicator (Function.uncurry P)) _
    exact hIP.integrable.indicator hT
  have H := integral_integral_swap hIF
  have hg1 (t : ℝ) (ht : t ∈ I) :
      (∫ y in I, F t y) = ∫ y in (0 : ℝ)..t, g (t-y) * f y := by
    change (∫ y in I, (Iic t).indicator (P t) y) = _
    rw [setIntegral_indicator measurableSet_Iic]
    have hset : I ∩ Iic t = Icc 0 t := by
      ext y
      change ((0 ≤ y ∧ y ≤ x) ∧ y ≤ t) ↔ 0 ≤ y ∧ y ≤ t
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans ht.2⟩,h.2⟩⟩
    rw [hset, intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    simp [P, max_eq_right (sub_nonneg.mpr hy.2), max_eq_right hy.1]
  have hg2 (y : ℝ) (hy : y ∈ I) :
      (∫ t in I, F t y) = (∫ t in (0 : ℝ)..(x-y), g t) * f y := by
    change (∫ t in I, (Ici y).indicator (fun t => P t y) t) = _
    rw [setIntegral_indicator measurableSet_Ici]
    have hset : I ∩ Ici y = Icc y x := by
      ext t
      change ((0 ≤ t ∧ t ≤ x) ∧ y ≤ t) ↔ y ≤ t ∧ t ≤ x
      exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hy.1.trans h.1,h.2⟩,h.1⟩⟩
    rw [hset]
    have heq : EqOn (fun t => P t y) (fun t => g (t-y)*f y) (Icc y x) := by
      intro t ht
      simp [P, max_eq_right (sub_nonneg.mpr ht.1), max_eq_right hy.1]
    rw [setIntegral_congr_fun measurableSet_Icc heq, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hy.2, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_right g y, sub_self]
  calc
    _ = ∫ t in I, ∫ y in I, F t y := by
      rw [intervalIntegral.integral_of_le hx, ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Icc (fun t ht => (hg1 t ht).symm)
    _ = ∫ y in I, ∫ t in I, F t y := H
    _ = _ := by
      rw [intervalIntegral.integral_of_le hx, ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Icc hg2

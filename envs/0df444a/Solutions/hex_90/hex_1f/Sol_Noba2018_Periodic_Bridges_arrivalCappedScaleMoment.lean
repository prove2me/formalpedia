-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.arrivalCappedScaleMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:31:29.077405+00:00
-- url     : https://prove2.me/submissions/a5a85e78-2454-4b42-81b9-b631919b5442

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (θ b : ℝ) (hθ : 0 < θ) (hb : 0 ≤ b)
    (hf : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W y) (Ioi 0)) :
    IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W (min b y)) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), Real.exp (-θ*y)*W (min b y)) =
      (∫ y in Ioi (0:ℝ), Real.exp (-θ*y)*W y) -
      (∫ y in Ioi b, Real.exp (-θ*y)*W y) + W b * Real.exp (-θ*b)/θ := by
  let f (y : ℝ) := Real.exp (-θ*y)*W y
  let g (y : ℝ) := Real.exp (-θ*y)*W (min b y)
  let e (y : ℝ) := Real.exp (-θ*y)
  have he : IntegrableOn e (Ioi b) := integrableOn_exp_mul_Ioi (neg_neg_of_pos hθ) b
  have H (y : ℝ) (hy : y ∈ Ioc (0:ℝ) b) : f y = g y := by
    simp [f,g,min_eq_right hy.2]
  have K (y : ℝ) (hy : y ∈ Ioi b) : e y*W b = g y := by
    simp [e,g,min_eq_left (show b ≤ y from (show b < y from hy).le)]
  have h1 : IntegrableOn g (Ioc (0:ℝ) b) :=
    (hf.mono_set Ioc_subset_Ioi_self).congr_fun H measurableSet_Ioc
  have h2' : IntegrableOn (fun y => e y*W b) (Ioi b) := he.mul_const (W b)
  have h2 : IntegrableOn g (Ioi b) := h2'.congr_fun K measurableSet_Ioi
  constructor
  · rw [← Ioc_union_Ioi_eq_Ioi hb]
    exact h1.union h2
  · have hJ : (∫ y in Ioi (0:ℝ), g y) = (∫ y in Ioc (0:ℝ) b, g y)+(∫ y in Ioi b, g y) := by
      conv_lhs => rw [← Ioc_union_Ioi_eq_Ioi hb,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2]
    have hV : (∫ y in Ioc (0:ℝ) b, g y) = (∫ y in Ioc (0:ℝ) b, f y) :=
      (setIntegral_congr_fun measurableSet_Ioc H).symm
    have hW : (∫ y in Ioi b, g y) = ∫ y in Ioi b, e y*W b :=
      (setIntegral_congr_fun measurableSet_Ioi K).symm
    have hExp : (∫ y in Ioi b, e y) = Real.exp (-θ*b)/θ := by
      simpa [e,div_eq_mul_inv] using (integral_exp_mul_Ioi (neg_neg_of_pos hθ) b)
    have hF := intervalIntegral.integral_Ioi_sub_Ioi hf hb
    rw [intervalIntegral.integral_of_le hb] at hF
    change (∫ y in Ioi (0:ℝ), g y) =
      (∫ y in Ioi (0:ℝ), f y)-(∫ y in Ioi b, f y)+W b*Real.exp (-θ*b)/θ
    rw [hJ,hV,hW,integral_mul_const,hExp,hF]
    ring

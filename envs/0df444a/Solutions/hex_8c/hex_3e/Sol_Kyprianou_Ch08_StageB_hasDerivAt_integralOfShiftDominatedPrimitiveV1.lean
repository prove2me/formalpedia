-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.hasDerivAt_integralOfShiftDominatedPrimitiveV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:29:29.286115+00:00
-- url     : https://prove2.me/submissions/ac0123c4-484d-4446-9bbe-64018764049b

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set Function intervalIntegral
open scoped Topology

private theorem integrable_Ioc_prod_of_shift_majorantV1
    (G : ℝ → ℝ → ℝ) (B : ℝ → ℝ) (a b : ℝ)
    (hG : Measurable (uncurry G)) (hBm : Measurable B) (hBi : Integrable B volume)
    (hDom : ∀ x y, ‖G x y‖ ≤ B (x-y)) :
    Integrable (uncurry G) ((volume.restrict (Ioc a b)).prod volume) := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hMm : Measurable (fun p : ℝ × ℝ => B (p.1-p.2)) :=
    hBm.comp (measurable_fst.sub measurable_snd)
  have hMi : Integrable (fun p : ℝ × ℝ => B (p.1-p.2)) (μ.prod volume) := by
    apply (integrable_prod_iff hMm.aestronglyMeasurable).2
    constructor
    · exact Eventually.of_forall fun x => (integrable_comp_sub_left B x).2 hBi
    · have heq : (fun x : ℝ => ∫ y : ℝ, ‖B (x-y)‖) =
          (fun _ : ℝ => ∫ y : ℝ, ‖B y‖) := by
        funext x
        exact integral_sub_left_eq_self (fun y : ℝ => ‖B y‖) volume x
      rw [heq]
      exact integrable_const _
  exact hMi.mono' hG.aestronglyMeasurable (Eventually.of_forall fun p => hDom p.1 p.2)


theorem solution
    (P D : ℝ → ℝ → ℝ) (A B : ℝ → ℝ)
    (hP : ∀ x, Integrable (P x) volume)
    (hD : Measurable (uncurry D)) (hBm : Measurable B) (hBi : Integrable B volume)
    (hDom : ∀ x y, ‖D x y‖ ≤ B (x-y))
    (hFTC : ∀ a b y, a ≤ b → (∫ s in a..b, D s y) = P b y - P a y)
    (hAc : Continuous A) (hA : ∀ x, A x = ∫ y : ℝ, D x y) (x : ℝ) :
    HasDerivAt (fun z : ℝ => ∫ y : ℝ, P z y) (A x) x := by
  let F : ℝ → ℝ := fun z => ∫ y : ℝ, P z y
  have hAB (a b : ℝ) (hab : a ≤ b) : ∫ s in a..b, A s = F b - F a := by
    simp_rw [hA, integral_of_le hab]
    calc
      _ = ∫ y : ℝ, ∫ s in a..b, D s y := by
        simp_rw [integral_of_le hab]
        exact integral_integral_swap (integrable_Ioc_prod_of_shift_majorantV1 D B a b hD hBm hBi hDom)
      _ = F b - F a := by
        simp_rw [hFTC a b _ hab]
        exact integral_sub (hP b) (hP a)
  have hAll (a b : ℝ) : (∫ s in a..b, A s) = F b - F a := by
    by_cases hab : a ≤ b
    · exact hAB a b hab
    · rw [integral_symm, hAB b a (le_of_not_ge hab), neg_sub]
  have hr : F = fun z : ℝ => (∫ s in (0 : ℝ)..z, A s) + F 0 := by
    funext z
    rw [hAll 0 z, sub_add_cancel]
  change HasDerivAt F (A x) x
  rw [hr]
  exact (integral_hasDerivAt_right (hAc.intervalIntegrable _ _)
    hAc.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hAc.continuousAt).add_const _




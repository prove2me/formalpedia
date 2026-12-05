-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.causalLocalizedIntegralEquationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:35:35.313751+00:00
-- url     : https://prove2.me/submissions/5e5ca63f-588f-4e6e-af96-8d38c4af64d2

import Definitions.hex_f7.hex_37.Def_Kyprianou_Ch08_CausalSmoothnessOperators_v1
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Theorems.hex_c9.hex_5b.Thm_Kyprianou_Ch08_StageB_integrable_mul_of_measurableNormBoundV1

open MeasureTheory Set Filter Function Metric Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology ContDiff Convolution
set_option autoImplicit false

private theorem localizedCausalIntegral_integrandV1 (x₀ : ℝ) (hx₀ : 0 < x₀)
    (D : PositiveRegularityCutoffsV1 x₀) (H u : ℝ → ℝ)
    (hHz : ∀ t ≤ 0, H t = 0) (huz : ∀ t ≤ 0, u t = 0) (x t : ℝ) :
    let S := D.β * H
    let Far := D.η * S
    let U := D.η * u
    let Tail := u-U
    let y := x-t
    D.χ x * H t * u y =
      S t * (D.χ x - D.χ y) * U y +
        D.χ x * Far t * Tail y + S t * (D.χ y * u y) := by
  dsimp
  let y := x-t
  have hloc : D.χ y * (D.η y * u y) = D.χ y * u y := by
    by_cases hy : D.χ y = 0
    · simp [hy]
    · have h := D.χsupport y hy
      rw [D.ηone y (by linarith [h.1]) h.2.le, one_mul]
  have hβ : D.χ x * H t * u y = D.χ x * (D.β t * H t) * u y := by
    by_cases hx : D.χ x = 0
    · simp [hx]
    by_cases ht : 0 < t
    · by_cases hy : 0 < y
      · have h := D.χsupport x hx
        have ht' : t ≤ 3*x₀/2 := by dsimp [y] at hy; linarith [h.2]
        rw [D.βone t ht.le ht', one_mul]
      · simp [huz y (le_of_not_gt hy)]
    · simp [hHz t (le_of_not_gt ht)]
  have hFar : D.χ x * (D.β t * H t) * (u y - D.η y * u y) =
      D.χ x * (D.η t * (D.β t * H t)) * (u y - D.η y * u y) := by
    by_cases hx : D.χ x = 0
    · simp [hx]
    by_cases ht : 0 < t
    · by_cases hy : 0 < y
      · have hb := D.χsupport x hx
        have hy_upper : y ≤ 3*x₀/2 := by dsimp [y]; linarith [hb.2]
        by_cases hya : x₀/4 ≤ y
        · rw [D.ηone y hya hy_upper]
          simp
        · have hta : x₀/4 ≤ t := by dsimp [y] at hya; linarith [hb.1]
          have htb : t ≤ 3*x₀/2 := by dsimp [y] at hy; linarith [hb.2]
          rw [D.ηone t hta htb, one_mul]
      · simp [huz y (le_of_not_gt hy)]
    · simp [hHz t (le_of_not_gt ht)]
  change D.χ x * H t * u y = _
  rw [hβ, ← hFar, ← hloc]
  ring
theorem solution
    (x₀ : ℝ) (hx₀ : 0 < x₀)
    (D : PositiveRegularityCutoffsV1 x₀) (H u F : ℝ → ℝ)
    (hH : Integrable H volume) (hu : Integrable u volume)
    (hHz : ∀ t ≤ 0, H t = 0) (huz : ∀ t ≤ 0, u t = 0)
    (hχBd : ∃ C : ℝ, ∀ x, ‖D.χ x‖ ≤ C)
    (hLoc : Continuous (D.η*u)) (hLocBd : ∃ C : ℝ, ∀ x, ‖(D.η*u) x‖ ≤ C)
    (hFar : Continuous (D.η*(D.β*H))) (hFarBd : ∃ C : ℝ, ∀ x, ‖(D.η*(D.β*H)) x‖ ≤ C)
    (hCut : Continuous (D.χ*u)) (hCutBd : ∃ C : ℝ, ∀ x, ‖(D.χ*u) x‖ ≤ C)
    (hEq : u = F + boundedTranslateIntegralV1 H u) :
    let S := D.β * H
    let Far := D.η * S
    let U := D.η * u
    let Tail := u-U
    let G := D.χ * F + shiftCommutatorV1 S D.χ U + D.χ * boundedTranslateIntegralV1 Far Tail
    D.χ * u = G + boundedTranslateIntegralV1 S (D.χ * u) := by
  dsimp
  let S := D.β * H
  let Far := D.η * S
  let U := D.η * u
  let Tail := u-U
  obtain ⟨Cχ,hCχ⟩ := hχBd
  obtain ⟨CU,hCU⟩ := hLocBd
  obtain ⟨CF,hCF⟩ := hFarBd
  obtain ⟨CV,hCV⟩ := hCutBd
  have hS : Integrable S volume := by
    rw [show S = H*D.β from mul_comm _ _]
    apply integrable_mul_of_measurableNormBoundV1 hH D.βsmooth.continuous.measurable 1
    intro t
    rw [Real.norm_of_nonneg (D.βrange t).1]
    exact (D.βrange t).2
  have hTail : Integrable Tail volume := by
    have hU : Integrable U volume := by
      rw [show U = u*D.η from mul_comm _ _]
      apply integrable_mul_of_measurableNormBoundV1 hu D.ηsmooth.continuous.measurable 1
      intro t
      rw [Real.norm_of_nonneg (D.ηrange t).1]
      exact (D.ηrange t).2
    exact hu.sub hU
  funext x
  have hP : Integrable (fun t : ℝ => S t * (D.χ x - D.χ (x-t)) * U (x-t)) volume := by
    let J := fun t : ℝ => (D.χ x - D.χ (x-t)) * U (x-t)
    have hjm : Measurable J :=
      (measurable_const.sub (D.χsmooth.continuous.measurable.comp (measurable_const.sub measurable_id))).mul
        (hLoc.measurable.comp (measurable_const.sub measurable_id))
    have hjbd (t : ℝ) : ‖J t‖ ≤ (Cχ+Cχ)*CU := by
      unfold J
      rw [norm_mul]
      have hn : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
      exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hCχ _) (hCχ _)))
        (hCU _) (norm_nonneg _) (by positivity)
    refine (integrable_mul_of_measurableNormBoundV1 hS hjm _ hjbd).congr ?_
    apply Eventually.of_forall
    intro t
    change S t * ((D.χ x - D.χ (x-t)) * U (x-t)) = _
    ring
  have hQ : Integrable (fun t : ℝ => D.χ x * (Far t * Tail (x-t))) volume := by
    have hT := ((integrable_comp_sub_left Tail x).2 hTail)
    have hh := integrable_mul_of_measurableNormBoundV1 hT hFar.measurable CF hCF
    refine (hh.const_mul (D.χ x)).congr ?_
    apply Eventually.of_forall
    intro t
    change D.χ x * (Tail (x-t) * Far t) = _
    ring
  have hR : Integrable (fun t : ℝ => S t * (D.χ (x-t) * u (x-t))) volume :=
    integrable_mul_of_measurableNormBoundV1 hS
      (hCut.measurable.comp (measurable_const.sub measurable_id)) CV (fun t => hCV (x-t))
  change D.χ x * u x =
    D.χ x * F x + shiftCommutatorV1 S D.χ U x +
      D.χ x * boundedTranslateIntegralV1 Far Tail x + boundedTranslateIntegralV1 S (D.χ*u) x
  rw [congrFun hEq x]
  simp only [Pi.add_apply, boundedTranslateIntegralV1, shiftCommutatorV1, Pi.mul_apply]
  rw [mul_add, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  simp only [add_assoc]
  rw [← integral_add hQ hR]
  have hADD := integral_add hP (hQ.add hR)
  simp only [Pi.add_apply] at hADD
  rw [← hADD]
  congr 1
  apply MeasureTheory.integral_congr_ae
  apply Eventually.of_forall
  intro t
  simpa only [Pi.add_apply, mul_assoc, add_assoc] using
    (localizedCausalIntegral_integrandV1 x₀ hx₀ D H u hHz huz x t)



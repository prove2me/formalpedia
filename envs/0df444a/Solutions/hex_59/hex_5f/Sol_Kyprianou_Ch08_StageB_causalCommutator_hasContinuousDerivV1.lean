-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.causalCommutator_hasContinuousDerivV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:31:03.1786+00:00
-- url     : https://prove2.me/submissions/ef8acedf-43fe-47b2-8778-9ef64d8e95d0

import Theorems.hex_8c.hex_3e.Thm_Kyprianou_Ch08_StageB_hasDerivAt_integralOfShiftDominatedPrimitiveV1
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


open Kyprianou.Ch08.StageB
private theorem causalCommutatorProduct_continuous_derivV1
    (H χ χ' : ℝ → ℝ) (L y : ℝ)
    (hχ : ∀ x, HasDerivAt χ (χ' x) x)
    (hLip : ∀ x z, ‖χ x - χ z‖ ≤ L * ‖x - z‖)
    (hHz : ∀ z ≤ 0, H z = 0)
    (hHd : DifferentiableOn ℝ H (Ioi (0 : ℝ)))
    (hWeighted : ContinuousAt (fun x : ℝ => x * H x) 0) :
    Continuous (fun x : ℝ => H (x - y) * (χ x - χ y)) ∧
    ∀ x ≠ y, HasDerivAt (fun z : ℝ => H (z - y) * (χ z - χ y))
      (deriv H (x - y) * (χ x - χ y) + H (x - y) * χ' x) x := by
  have hD (x : ℝ) (hx : x ≠ y) : HasDerivAt (fun z : ℝ => H (z - y) * (χ z - χ y))
      (deriv H (x - y) * (χ x - χ y) + H (x - y) * χ' x) x := by
    have hdiff : DifferentiableAt ℝ H (x - y) := by
      rcases lt_or_gt_of_ne hx with hxy | hxy
      · have hEq : H =ᶠ[𝓝 (x-y)] (fun _ : ℝ => 0) := by
          filter_upwards [Iio_mem_nhds (sub_neg.mpr hxy)] with z hz
          exact hHz z (le_of_lt hz)
        exact ((hasDerivAt_const (x-y) (0 : ℝ)).congr_of_eventuallyEq hEq).differentiableAt
      · exact (hHd _ (sub_pos.mpr hxy)).differentiableAt (Ioi_mem_nhds (sub_pos.mpr hxy))
    have hxsub : HasDerivAt (fun z : ℝ => z - y) 1 x := (hasDerivAt_id x).sub_const y
    have hHcomp : HasDerivAt (fun z : ℝ => H (z-y)) (deriv H (x-y)) x := by
      simpa only [Function.comp_def, mul_one] using hdiff.hasDerivAt.comp x hxsub
    exact hHcomp.mul ((hχ x).sub_const (χ y))
  refine ⟨continuous_iff_continuousAt.mpr (fun x => ?_), hD⟩
  by_cases hx : x = y
  · subst x
    change Tendsto (fun x : ℝ => H (x - y) * (χ x - χ y)) (𝓝 y)
      (𝓝 (H (y - y) * (χ y - χ y)))
    simp only [sub_self, mul_zero]
    have hT : Tendsto (fun x : ℝ => L * ‖(x - y) * H (x - y)‖) (𝓝 y) (𝓝 0) := by
      have hxy : Tendsto (fun x : ℝ => x - y) (𝓝 y) (𝓝 0) := by
        simpa only [id_eq, sub_self] using
          ((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 y) (𝓝 y)).sub_const y)
      have h : Tendsto (fun x : ℝ => x * H x) (𝓝 0) (𝓝 0) := by
        simpa only [zero_mul] using hWeighted.tendsto
      simpa only [Function.comp_apply, norm_zero, mul_zero] using (h.comp hxy).norm.const_mul L
    refine squeeze_zero_norm ?_ hT
    intro x
    calc
      _ = ‖H (x-y)‖ * ‖χ x - χ y‖ := norm_mul _ _
      _ ≤ ‖H (x-y)‖ * (L * ‖x-y‖) := mul_le_mul_of_nonneg_left (hLip x y) (norm_nonneg _)
      _ = L * ‖(x-y) * H (x-y)‖ := by rw [norm_mul]; ac_rfl
  · exact (hD x hx).continuousAt


open MeasureTheory Set Filter intervalIntegral
open scoped Topology

private theorem intervalFTC_of_continuous_deriv_off_one_pointV1
    (F F' : ℝ → ℝ) (c a b : ℝ)
    (hF : Continuous F)
    (hD : ∀ x ≠ c, HasDerivAt F (F' x) x)
    (hI : ∀ u v, IntervalIntegrable F' volume u v) :
    (∫ x in a..b, F' x) = F b - F a := by
  have hSingle (u v : ℝ) (huv : u < v) (hc : c ∉ Ioo u v) :
      (∫ x in u..v, F' x) = F v - F u := by
    exact integral_eq_sub_of_hasDerivAt_of_tendsto huv
      (fun x hx => hD x (fun h => hc (h ▸ hx))) (hI u v)
      (hF.continuousAt.continuousWithinAt) (hF.continuousAt.continuousWithinAt)
  have hOrd (u v : ℝ) (huv : u ≤ v) : (∫ x in u..v, F' x) = F v - F u := by
    rcases huv.eq_or_lt with heq | hu
    · simp [heq]
    by_cases hc : c ∈ Ioo u v
    · rw [← integral_add_adjacent_intervals (hI u c) (hI c v),
          hSingle u c hc.1 (fun h => lt_irrefl c h.2),
          hSingle c v hc.2 (fun h => lt_irrefl c h.1)]
      abel
    · exact hSingle u v hu hc
  by_cases hab : a ≤ b
  · exact hOrd a b hab
  · rw [integral_symm, hOrd b a (le_of_not_ge hab), neg_sub]


open MeasureTheory Set Filter Function

theorem solution
    (H χ χ' u : ℝ → ℝ) (L C C' M : ℝ)
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hH : Integrable H volume) (hHm : Measurable H)
    (hHz : ∀ z ≤ 0, H z = 0)
    (hHd : DifferentiableOn ℝ H (Ioi (0 : ℝ)))
    (hWeighted : ContinuousAt (fun x : ℝ => x * H x) 0)
    (hWI : Integrable (fun x : ℝ => x * deriv H x) volume)
    (hχ : ∀ x, HasDerivAt χ (χ' x) x) (hχ' : Continuous χ')
    (hLip : ∀ x z, ‖χ x - χ z‖ ≤ L * ‖x-z‖)
    (hχbd : ∀ x, ‖χ x‖ ≤ C) (hχ'bd : ∀ x, ‖χ' x‖ ≤ C')
    (huc : Continuous u) (hubd : ∀ x, ‖u x‖ ≤ M) :
    ContDiff ℝ 1 (fun x : ℝ => ∫ y : ℝ, H (x-y) * (χ x-χ y) * u y) := by
  let P : ℝ → ℝ → ℝ := fun x y => H (x-y) * (χ x-χ y) * u y
  let D : ℝ → ℝ → ℝ := fun x y =>
    (deriv H (x-y) * (χ x-χ y) + H (x-y) * χ' x) * u y
  let B : ℝ → ℝ := fun t => (L * ‖t * deriv H t‖ + C' * ‖H t‖) * M
  let F : ℝ → ℝ := fun x => ∫ y : ℝ, P x y
  let A : ℝ → ℝ := fun x => ∫ t : ℝ, D x (x-t)
  have hχc : Continuous χ := continuous_iff_continuousAt.mpr fun x => (hχ x).continuousAt
  have hBi : Integrable B volume := ((hWI.norm.const_mul L).add (hH.norm.const_mul C')).mul_const M
  have hBm : Measurable B :=
    (measurable_const.mul (measurable_id.mul (measurable_deriv H)).norm |>.add
      (measurable_const.mul hHm.norm)).mul measurable_const
  have hPm : Measurable (uncurry P) :=
    ((hHm.comp (measurable_fst.sub measurable_snd)).mul
      ((hχc.measurable.comp measurable_fst).sub (hχc.measurable.comp measurable_snd))).mul
      (huc.measurable.comp measurable_snd)
  have hDm : Measurable (uncurry D) :=
    (((measurable_deriv H).comp (measurable_fst.sub measurable_snd) |>.mul
      ((hχc.measurable.comp measurable_fst).sub (hχc.measurable.comp measurable_snd))).add
      ((hHm.comp (measurable_fst.sub measurable_snd)).mul (hχ'.measurable.comp measurable_fst))).mul
      (huc.measurable.comp measurable_snd)
  have hDbd (x y : ℝ) : ‖D x y‖ ≤ B (x-y) := by
    unfold D B
    rw [norm_mul]
    apply mul_le_mul _ (hubd y) (norm_nonneg _) (by positivity)
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_mul]
    calc
      _ ≤ ‖deriv H (x-y)‖ * (L * ‖x-y‖) + ‖H (x-y)‖ * C' :=
        add_le_add (mul_le_mul_of_nonneg_left (hLip x y) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hχ'bd x) (norm_nonneg _))
      _ = _ := by ring
  have hPi (x : ℝ) : Integrable (P x) volume := by
    have h := ((integrable_comp_sub_left H x).2 hH).norm.mul_const ((C+C)*M)
    apply h.mono' (hPm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    apply Eventually.of_forall
    intro y
    change ‖H (x-y) * (χ x - χ y) * u y‖ ≤ _
    rw [norm_mul, norm_mul, mul_assoc]
    gcongr
    · exact (norm_sub_le _ _).trans (add_le_add (hχbd x) (hχbd y))
    · exact hubd y
  have hInt (y a b : ℝ) : IntervalIntegrable (fun x => D x y) volume a b := by
    apply Integrable.intervalIntegrable
    have h := (measurePreserving_add_right (volume : Measure ℝ) (-y)).integrable_comp_of_integrable hBi
    exact h.mono' (hDm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [sub_eq_add_neg, Function.comp_apply] using hDbd x y)
  have hSlice (y : ℝ) := causalCommutatorProduct_continuous_derivV1 H χ χ' L y
    hχ hLip hHz hHd hWeighted
  have hFTC (a b y : ℝ) (_ : a ≤ b) : ∫ s in a..b, D s y = P b y - P a y :=
    intervalFTC_of_continuous_deriv_off_one_pointV1 (fun x => P x y) (fun x => D x y) y a b
      ((hSlice y).1.mul continuous_const)
      (fun x hx => ((hSlice y).2 x hx).mul_const (u y)) (hInt y)
  have hAeq (x : ℝ) : A x = ∫ y : ℝ, D x y :=
    integral_sub_left_eq_self (D x) volume x
  have hAc : Continuous A := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    change Tendsto (fun v : ℝ => ∫ t : ℝ, D v (v-t)) (𝓝 x)
      (𝓝 (∫ t : ℝ, D x (x-t)))
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hBi ?_
    · exact Eventually.of_forall fun v =>
        (hDm.comp (measurable_const.prodMk (measurable_const.sub measurable_id))).aestronglyMeasurable
    · exact Eventually.of_forall fun v => Eventually.of_forall fun t => by
        simpa only [sub_sub_cancel] using hDbd v (v-t)
    · apply Eventually.of_forall
      intro t
      have hA' (v : ℝ) : D v (v-t) =
          (deriv H t * (χ v - χ (v-t)) + H t * χ' v) * u (v-t) := by
        simp only [D, sub_sub_cancel]
      simp_rw [hA']
      have hc : Continuous (fun v : ℝ => v-t) := continuous_id.sub continuous_const
      exact ((((continuous_const.mul (hχc.sub (hχc.comp hc))).add (continuous_const.mul hχ')).mul
        (huc.comp hc)).continuousAt).tendsto
  have hDerv (x : ℝ) : HasDerivAt F (A x) x :=
    hasDerivAt_integralOfShiftDominatedPrimitiveV1 P D A B hPi hDm hBm hBi hDbd hFTC hAc hAeq x
  change ContDiff ℝ 1 F
  rw [contDiff_one_iff_deriv]
  exact ⟨fun x => (hDerv x).differentiableAt,
    hAc.congr (fun x => (hDerv x).deriv.symm)⟩


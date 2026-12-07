-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.right_continuous_primitive_is_adapted
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:52:48.710729+00:00
-- url     : https://prove2.me/submissions/83b7ff21-39ce-40ff-99cf-3ddb420baf0d

import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (F : Filtration ℝ≥0 m) (L : ℝ≥0 → Ω → ℝ)
    (hL : ∀ t, Measurable[F t] (L t))
    (hR : ∀ w t, ContinuousWithinAt (fun s => L s w) (Ici t) t) (t : ℝ≥0) :
    StronglyMeasurable[F t] (fun w => ∫ r in Ioc (0 : ℝ) (t : ℝ), L (Real.toNNReal r) w) := by
  let V (r : ℝ≥0) := L (min r t)
  have hV (r : ℝ≥0) : Measurable[F t] (V r) :=
    (hL (min r t)).mono (F.mono (min_le_right _ _)) le_rfl
  have hVR (w : Ω) (r : ℝ≥0) : ContinuousWithinAt (fun a => V a w) (Ici r) r := by
    have H : Tendsto (fun a : ℝ≥0 => min a t) (𝓝[≥] r) (𝓝[≥] (min r t)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · exact ((continuous_id.min continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      · exact Filter.mem_of_superset (self_mem_nhdsWithin : Ici r ∈ 𝓝[≥] r) (fun a h => by change min r t ≤ min a t; exact min_le_min (show r ≤ a from h) le_rfl)
    exact (show Tendsto (fun a => L a w) (𝓝[≥] (min r t)) (𝓝 (L (min r t) w)) from
      hR w (min r t)).comp H
  let y (p : Ω × ℝ) := V (Real.toNNReal p.2) p.1
  have hv : @Measurable (ℝ≥0 × Ω) ℝ ((inferInstance : MeasurableSpace ℝ≥0).prod (F t)) _ (fun z => V z.1 z.2) :=
    @AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation Ω (F t) V hV hVR
  have hy : @Measurable (Ω × ℝ) ℝ ((F t).prod (inferInstance : MeasurableSpace ℝ)) _ y :=
    hv.comp ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)
  let ν := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) (t : ℝ))
  letI : MeasurableSpace Ω := F t
  have hh : StronglyMeasurable[F t] (fun w => ∫ r, y (w,r) ∂ν) :=
    hy.stronglyMeasurable.integral_prod_right'
  convert hh using 1
  ext w
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  have H : Real.toNNReal r ≤ t := by
    change (Real.toNNReal r : ℝ) ≤ (t : ℝ)
    rw [Real.coe_toNNReal _ hr.1.le]
    exact hr.2
  simp [y,V,min_eq_left H]

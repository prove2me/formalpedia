-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.independentClockResidualKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:31:51.026291+00:00
-- url     : https://prove2.me/submissions/967071d7-e3db-4e3b-99c5-b53a9cb2887c

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.WithTop

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Integrating an independently sampled horizon after a measurable finite
time mark leaves a fresh horizon with the appropriate survival prefactor.
Tonelli gives the result for any nonnegative measurable test, not just a
bounded one. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : Measure (WithTop ℝ≥0)) [IsFiniteMeasure M]
    (a : ℝ≥0 → ℝ≥0∞)
    (hResidual : ∀ t : ℝ≥0,
      (M.restrict (Ioi (t : WithTop ℝ≥0))).map
        (fun u : WithTop ℝ≥0 => u - (t : WithTop ℝ≥0)) = a t • M)
    (T : Ω → ℝ≥0) (hT : Measurable T)
    (H : Ω × WithTop ℝ≥0 → ℝ≥0∞) (hH : Measurable H) :
    let B := {p : Ω × WithTop ℝ≥0 | (T p.1 : WithTop ℝ≥0) < p.2}
    (∫⁻ p, B.indicator (fun z => H (z.1, z.2 - (T z.1 : WithTop ℝ≥0))) p
      ∂(μ.prod M)) =
    ∫⁻ ω, a (T ω) * (∫⁻ u, H (ω, u) ∂M) ∂μ := by
  intro B
  let R := fun p : Ω × WithTop ℝ≥0 => p.2 - (T p.1 : WithTop ℝ≥0)
  have hR : Measurable R := by
    have peq : R = fun p => if p.2 = ⊤ then ⊤ else
        ((p.2.untopD 0 - T p.1 : ℝ≥0) : WithTop ℝ≥0) := by
      funext p
      rcases p with ⟨ω,u⟩
      induction u using WithTop.recTopCoe with
      | top =>
        change (⊤ : WithTop ℝ≥0) - (T ω : WithTop ℝ≥0) =
          if (⊤ : WithTop ℝ≥0) = ⊤ then ⊤ else _
        rw [if_pos rfl, WithTop.top_sub_coe]
      | coe u => simp only [R, WithTop.coe_ne_top, if_false, WithTop.untopD_coe, WithTop.coe_sub]
    rw [peq]
    exact measurable_const.ite ((measurableSet_singleton (⊤ : WithTop ℝ≥0)).preimage
      measurable_snd) (((measurable_snd.untopD 0).sub (hT.comp measurable_fst)).withTop_coe)
  have hB : MeasurableSet B :=
    measurableSet_lt (hT.comp measurable_fst).withTop_coe measurable_snd
  have hMeas : Measurable (B.indicator (fun z => H (z.1, R z))) :=
    (hH.comp (measurable_fst.prodMk hR)).indicator hB
  rw [lintegral_prod _ hMeas.aemeasurable]
  apply lintegral_congr
  intro ω
  let S := Ioi (T ω : WithTop ℝ≥0)
  let f := fun z : WithTop ℝ≥0 => H (ω, z)
  have hm : Measurable f := hH.comp (measurable_const.prodMk measurable_id)
  have hRω : Measurable (fun z : WithTop ℝ≥0 => z - (T ω : WithTop ℝ≥0)) :=
    hR.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ y, S.indicator (fun z => f (z - (T ω : WithTop ℝ≥0))) y ∂M) =
    a (T ω) * ∫⁻ y, f y ∂M
  rw [lintegral_indicator measurableSet_Ioi, ← lintegral_map hm hRω,
    hResidual (T ω), lintegral_smul_measure, smul_eq_mul]

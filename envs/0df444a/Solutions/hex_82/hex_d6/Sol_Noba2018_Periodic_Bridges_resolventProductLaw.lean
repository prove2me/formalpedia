-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.resolventProductLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:37:39.648022+00:00
-- url     : https://prove2.me/submissions/e1cec9b8-a204-4f76-beae-5eba1d240859

import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_ec.hex_7b.Thm_Noba2018_Periodic_Bridges_discounted_independent_arrival_density
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r y : ℝ) (hr : 0 < r)
    (U : Measure ℝ) (hU : IsHalflineKilledResolvent P (shifted L.X y) (q+r) U) :
    let Q := P.prod (expMeasure r)
    let E := {w : Ω × ℝ | (w.2.toNNReal : WithTop ℝ≥0) < tauMinus (shifted L.X y) 0 w.1}
    let D := fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))
    (Q.withDensity (E.indicator D)).map (fun w : Ω × ℝ => y+L.X w.2.toNNReal w.1) =
      ENNReal.ofReal r • U := by
  letI : IsProbabilityMeasure P := L.isProbability
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let Y := shifted L.X y
  let τ (w : Ω) : ℝ≥0∞ := tauMinus Y 0 w
  have hY (t : ℝ≥0) : Measurable (Y t) :=
    measurable_const.add ((L.adapted t).mono (𝓕.le t) le_rfl)
  have hR (w : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => Y s w) (Ici t) t :=
    continuousWithinAt_const.add (L.rightCont w t)
  have hJ : Measurable (fun z : ℝ≥0 × Ω => Y z.1 z.2) :=
    rightContinuous_measurable_sections_joint_evaluation Y hY hR
  have hτ : Measurable τ := by
    let trace (w : Ω) : ℝ≥0 → ℝ := fun t => L.X t w
    let S := Set.range trace
    let κ (w : Ω) : S := ⟨trace w,⟨w,rfl⟩⟩
    let Z (t : ℝ≥0) (w : S) : ℝ := y+w.val t
    have hm (t : ℝ≥0) : Measurable (L.X t) := (L.adapted t).mono (𝓕.le t) le_rfl
    have htrace : Measurable trace := measurable_pi_lambda _ hm
    have hκ : Measurable κ := htrace.subtype_mk
    have hZm (t : ℝ≥0) : Measurable (Z t) :=
      measurable_const.add ((measurable_pi_apply t).comp measurable_subtype_coe)
    have hZR (w : S) (t : ℝ≥0) : ContinuousWithinAt (fun s => Z s w) (Ici t) t := by
      obtain ⟨v,hv⟩ := w.property
      change ContinuousWithinAt (fun s => y+w.val s) (Ici t) t
      rw [← hv]
      exact continuousWithinAt_const.add (L.rightCont v t)
    exact (strict_passage_extended_clocks_measurable Z 0 hZm hZR).2.comp hκ
  let Q := P.prod (expMeasure r)
  let E := {w : Ω × ℝ | (w.2.toNNReal : ℝ≥0∞) < τ w.1}
  let D := fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))
  let k := fun w : Ω × ℝ => Y w.2.toNNReal w.1
  change (Q.withDensity (E.indicator D)).map k = ENNReal.ofReal r • U
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_snd.real_toNNReal.coe_nnreal_ennreal (hτ.comp measurable_fst)
  have hD : Measurable D := ((measurable_const.mul measurable_snd).exp).ennreal_ofReal
  have hk : Measurable k := hJ.comp (measurable_snd.real_toNNReal.prodMk measurable_fst)
  ext A hA
  rw [Measure.map_apply hk hA, withDensity_apply _ (hk hA), Measure.smul_apply]
  let B : Set (ℝ≥0 × Ω) := {w | (w.1 : ℝ≥0∞) < τ w.2 ∧ Y w.1 w.2 ∈ A}
  let F : ℝ≥0 × Ω → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hB : MeasurableSet B :=
    (measurableSet_lt measurable_fst.coe_nnreal_ennreal (hτ.comp measurable_snd)).inter (hJ hA)
  have hF : Measurable F := measurable_const.indicator hB
  have hId : (∫⁻ z in k ⁻¹' A, E.indicator D z ∂Q) =
      ∫⁻ z : Ω × ℝ, ENNReal.ofReal (Real.exp (-q*z.2))*F (z.2.toNNReal,z.1) ∂Q := by
    rw [← lintegral_indicator (hk hA)]
    apply lintegral_congr
    intro z
    by_cases h : k z ∈ A <;> by_cases he : z ∈ E <;>
      simp [k,E,B,D,F,Set.indicator] at h he ⊢ <;> simp [h,he]
  rw [hId, Noba2018.Periodic.Bridges.discounted_independent_arrival_density P F hF q r hr, hU.2 A hA]
  congr 1
  apply lintegral_congr
  intro t
  congr 1
  have hS : MeasurableSet {w | (t : ℝ≥0∞) < τ w ∧ Y t w ∈ A} :=
    (measurableSet_lt measurable_const hτ).inter (hY t hA)
  exact (lintegral_indicator_const (μ := P) hS 1).trans (one_mul _)

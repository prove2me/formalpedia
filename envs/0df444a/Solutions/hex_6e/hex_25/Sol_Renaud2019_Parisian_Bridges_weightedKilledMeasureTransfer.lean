-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.weightedKilledMeasureTransfer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:55:42.704704+00:00
-- url     : https://prove2.me/submissions/62983cca-84b3-4847-bd64-dec9f6ae2f0c

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set Function
open scoped ENNReal

theorem solution {I Ω S : Type*} [MeasurableSpace I] [MeasurableSpace Ω] [MeasurableSpace S]
    (M : Measure I) [SFinite M] (P : Measure Ω) [SFinite P]
    (v : I × Ω → S) (hv : Measurable v)
    (D : Set (I × Ω)) (hD : MeasurableSet D)
    (d : I → ℝ≥0∞) (hd : Measurable d) (ν : Measure S)
    (hν : ∀ A : Set S, MeasurableSet A →
      ν A = ∫⁻ t, d t * P {w | (t,w) ∈ D ∧ v (t,w) ∈ A} ∂M)
    (g : S → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ t, d t * (∫⁻ w in {w | (t,w) ∈ D}, g (v (t,w)) ∂P) ∂M) = ∫⁻ z, g z ∂ν := by
  let M' := M.withDensity d
  let j (t : I) := ∫⁻ w in {w | (t,w) ∈ D}, g (v (t,w)) ∂P
  have hInd : Measurable (D.indicator (g ∘ v)) := (hg.comp hv).indicator hD
  have hIndEq (t : I) : j t = ∫⁻ w, D.indicator (g ∘ v) (t,w) ∂P := by
    have hft : Measurable (fun w : Ω => (t,w)) := measurable_const.prodMk measurable_id
    have hdT : MeasurableSet {w : Ω | (t,w) ∈ D} := hft hD
    dsimp only [j]
    rw [← lintegral_indicator hdT (fun w => g (v (t,w)))]
    apply lintegral_congr
    intro w
    by_cases hw : (t,w) ∈ D <;> simp [hw]
  have hj : Measurable j := by
    rw [show j = _ from funext hIndEq]
    exact hInd.lintegral_prod_right'
  have hMap : ((M'.prod P).restrict D).map v = ν := by
    apply Measure.ext
    intro A hA
    have H := (hv hA).inter hD
    rw [Measure.map_apply hv hA, Measure.restrict_apply (hv hA), Measure.prod_apply H, hν A hA]
    unfold M'
    rw [lintegral_withDensity_eq_lintegral_mul M hd]
    · apply lintegral_congr
      intro t
      have hset : Prod.mk t ⁻¹' (v ⁻¹' A ∩ D) =
          {w | (t,w) ∈ D ∧ v (t,w) ∈ A} := by
        ext w
        exact and_comm
      change d t * P (Prod.mk t ⁻¹' (v ⁻¹' A ∩ D)) = _
      rw [hset]
    · exact measurable_measure_prodMk_left H
  calc
    _ = ∫⁻ t, j t ∂M' := (lintegral_withDensity_eq_lintegral_mul M hd hj).symm
    _ = ∫⁻ t, ∫⁻ w, D.indicator (g ∘ v) (t,w) ∂P ∂M' :=
      lintegral_congr hIndEq
    _ = ∫⁻ z, D.indicator (g ∘ v) z ∂M'.prod P :=
      lintegral_lintegral hInd.aemeasurable
    _ = ∫⁻ z in D, g (v z) ∂M'.prod P := lintegral_indicator hD _
    _ = ∫⁻ z, g z ∂((M'.prod P).restrict D).map v := (lintegral_map hg hv).symm
    _ = _ := by rw [hMap]

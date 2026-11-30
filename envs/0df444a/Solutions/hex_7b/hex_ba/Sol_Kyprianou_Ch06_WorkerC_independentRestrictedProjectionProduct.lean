-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.independentRestrictedProjectionProduct
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:51:33.907498+00:00
-- url     : https://prove2.me/submissions/278ca551-2368-4be8-8352-d43d70732883

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Measure ProbabilityTheory Set Function
open scoped ENNReal
set_option autoImplicit false

/-- The law of two projected independent variables, restricted to separate
measurable events, is the product of the two restricted projected laws. -/
theorem solution {Omega A B C D : Type} [MeasurableSpace Omega]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (U : Omega → A) (V : Omega → B) (hU : Measurable U) (hV : Measurable V)
    (hI : IndepFun U V P)
    (f : A → C) (g : B → D) (hf : Measurable f) (hg : Measurable g)
    (E : Set A) (K : Set B) (hE : MeasurableSet E) (hK : MeasurableSet K) :
    (P.restrict (U ⁻¹' E ∩ V ⁻¹' K)).map (fun w => (f (U w),g (V w))) =
      (((P.map U).restrict E).map f).prod (((P.map V).restrict K).map g) := by
  let H : Omega → A × B := fun w => (U w,V w)
  let J : A × B → C × D := fun z => (f z.1,g z.2)
  have hH : Measurable H := hU.prodMk hV
  have hJ : Measurable J := (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  have hHK : H ⁻¹' (E ×ˢ K) = U ⁻¹' E ∩ V ⁻¹' K := rfl
  have hRestrict : (P.restrict (H ⁻¹' (E ×ˢ K))).map H =
      (P.map H).restrict (E ×ˢ K) := by
    ext S hS
    rw [Measure.map_apply hH hS,Measure.restrict_apply (hH hS),
      Measure.restrict_apply hS,Measure.map_apply hH (hS.inter (hE.prod hK))]
    rfl
  have hMap : P.map H = (P.map U).prod (P.map V) :=
    hI.map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable
  letI : IsProbabilityMeasure (P.map U) := Measure.isProbabilityMeasure_map hU.aemeasurable
  letI : IsProbabilityMeasure (P.map V) := Measure.isProbabilityMeasure_map hV.aemeasurable
  change (P.restrict (U ⁻¹' E ∩ V ⁻¹' K)).map (J ∘ H) = _
  rw [← hHK,← Measure.map_map hJ hH,hRestrict,hMap,← Measure.prod_restrict]
  exact (Measure.map_prod_map ((P.map U).restrict E) ((P.map V).restrict K) hf hg).symm

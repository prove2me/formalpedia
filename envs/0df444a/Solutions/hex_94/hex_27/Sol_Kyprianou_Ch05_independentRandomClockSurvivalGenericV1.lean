-- Prove2me | solution 1 for Kyprianou.Ch05.independentRandomClockSurvivalGenericV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:34:36.573545+00:00
-- url     : https://prove2.me/submissions/1268e097-5048-48a3-951e-95848b547dca

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → E) (hW : AEMeasurable W P) (death : Ω → WithTop NNReal)
    (hd : Measurable death) (hi : IndepFun death W P) (η : ℝ)
    (hSurv : ∀ t : NNReal, P {w : Ω | (t : WithTop NNReal) < death w} =
      ENNReal.ofReal (Real.exp (-η*(t : ℝ))))
    (T : E → ENNReal) (hT : Measurable T) (C : Set E) (hC : MeasurableSet C) :
    P {w | W w ∈ C ∧ T (W w) < (death w : ENNReal)} =
      ∫⁻ f, if f ∈ C ∧ T f ≠ ⊤ then
        ENNReal.ofReal (Real.exp (-η * (T f).toReal)) else 0 ∂(P.map W) := by
  classical
  haveI : IsProbabilityMeasure (P.map death) := Measure.isProbabilityMeasure_map hd.aemeasurable
  have hmap := hi.symm.map_prod_eq_prod_map_map hW hd.aemeasurable
  let E : Set (E × WithTop NNReal) :=
    {z | z.1 ∈ C ∧ T z.1 < z.2}
  have hE : MeasurableSet E := (hC.preimage measurable_fst).inter
    (measurableSet_lt (hT.comp measurable_fst) measurable_snd)
  change P ((fun w => (W w,death w)) ⁻¹' E) = _
  rw [← Measure.map_apply_of_aemeasurable (hW.prodMk hd.aemeasurable) hE,
    hmap,Measure.prod_apply hE]
  apply lintegral_congr
  intro f
  by_cases hc : f ∈ C
  · by_cases ht : T f = ⊤
    · have he : Prod.mk f ⁻¹' E = ∅ := by
        ext e
        change (f ∈ C ∧ T f < e) ↔ False
        rw [ht]
        exact iff_false_intro (fun h => not_lt_of_ge le_top h.2)
      rw [he,measure_empty,if_neg (fun h => h.2 ht)]
    · let u : NNReal := (T f).toNNReal
      have hcoe : (u : ENNReal) = T f := ENNReal.coe_toNNReal ht
      have he : Prod.mk f ⁻¹' E = Ioi (u : WithTop NNReal) := by
        ext e
        change (f ∈ C ∧ T f < (e : ENNReal)) ↔ (u : WithTop NNReal) < e
        rw [← hcoe]
        exact and_iff_right hc
      rw [he,Measure.map_apply hd measurableSet_Ioi,if_pos ⟨hc,ht⟩]
      have hs := hSurv u
      change P (death ⁻¹' Ioi (u : WithTop NNReal)) =
        ENNReal.ofReal (Real.exp (-η * (u : ℝ))) at hs
      exact hs
  · simp [E,hc]

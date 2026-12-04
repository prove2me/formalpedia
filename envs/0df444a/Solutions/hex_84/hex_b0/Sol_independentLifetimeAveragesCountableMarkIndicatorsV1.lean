-- Prove2me | solution 1 for independentLifetimeAveragesCountableMarkIndicatorsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:43:50.781361+00:00
-- url     : https://prove2.me/submissions/bf817a11-1591-429e-814b-a63112a64b52

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.Complex.Exponential
open Set Filter MeasureTheory
open scoped ENNReal NNReal
set_option autoImplicit false
open Classical

/-- Independent killing of a countable marked family gives the
survival-weighted sum, even when the count expectation is infinite. -/
theorem solution
    {Ω I : Type} [MeasurableSpace Ω] [Countable I]
    (P : Measure Ω) [SigmaFinite P]
    (mu : Measure (WithTop NNReal)) [IsProbabilityMeasure mu]
    (t : I → Ω → NNReal) (hT : ∀ i, Measurable (t i))
    (A : I → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (eta : ℝ) (hLife : ∀ s : NNReal,
      mu (Ioi (s : WithTop NNReal)) = ENNReal.ofReal (Real.exp (-eta*(s:ℝ)))) :
    (∫⁻ z : Ω × WithTop NNReal, ∑' i : I,
      if z.1 ∈ A i ∧ (t i z.1 : WithTop NNReal) < z.2 then (1:ENNReal) else 0 ∂(P.prod mu)) =
    ∫⁻ w, ∑' i : I, if w ∈ A i then ENNReal.ofReal (Real.exp (-eta*(t i w:ℝ))) else 0 ∂P := by
  classical
  let f (i : I) (p : Ω × WithTop NNReal) :=
    if p.1 ∈ A i ∧ (t i p.1 : WithTop NNReal) < p.2 then (1:ENNReal) else 0
  have hf (i : I) : Measurable (f i) :=
    measurable_const.ite ((hA i).preimage measurable_fst |>.inter
      (measurableSet_lt (WithTop.measurable_coe.comp ((hT i).comp measurable_fst))
        measurable_snd)) measurable_const
  change (∫⁻ z : Ω × WithTop NNReal, ∑' i : I, f i z ∂(P.prod mu)) = _
  rw [lintegral_prod _ (Measurable.ennreal_tsum hf).aemeasurable]
  apply lintegral_congr
  intro w
  have hf' (i : I) : Measurable (fun u : WithTop NNReal => f i (w,u)) :=
    (hf i).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_tsum (fun i => (hf' i).aemeasurable)]
  apply tsum_congr
  intro i
  by_cases hw : w ∈ A i
  · have hC : (fun u : WithTop NNReal => f i (w,u)) =
        (Ioi (t i w : WithTop NNReal)).indicator (fun _ => (1:ENNReal)) := by
      funext u
      by_cases hu : (t i w : WithTop NNReal) < u
      · rw [indicator_of_mem (show u ∈ Ioi (t i w : WithTop NNReal) from hu)]
        exact if_pos ⟨hw,hu⟩
      · rw [indicator_of_notMem (show u ∉ Ioi (t i w : WithTop NNReal) from hu)]
        exact if_neg (fun h => hu h.2)
    rw [hC,if_pos hw]
    change (∫⁻ u : WithTop NNReal, (Ioi (t i w : WithTop NNReal)).indicator (fun _ => (1:ENNReal)) u ∂mu) = _
    exact (lintegral_indicator_one measurableSet_Ioi).trans (hLife _)
  · have h0 : (fun u : WithTop NNReal => f i (w,u)) = fun _ => (0:ENNReal) := by
      funext u
      exact if_neg (fun h => hw h.1)
    rw [h0,lintegral_zero,if_neg hw]

-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.abstractPoissonRandomMeasureAEModificationV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:18:40.344184+00:00
-- url     : https://prove2.me/submissions/13bfbfca-84a7-488e-aef3-dd6b6e41950b

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

/-- An almost-sure modification with measurable count evaluations
preserves the complete abstract Poisson random measure property. -/
theorem solution {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P] (nu : Measure E)
    (N M : Omega → Measure E)
    (hN : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P nu N)
    (hM : Measurable M) (heq : N =ᵐ[P] M) :
    Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P nu M := by
  rcases hN with ⟨⟨hm,hi,hlaw,hinf,hind⟩,hcounts⟩
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro A hA
    exact (Measure.measurable_coe hA).comp hM
  · intro A hA hf
    filter_upwards [hi A hA hf,heq] with w hw hw'
    simpa [← hw'] using hw
  · intro A hA hf
    rw [← Measure.map_congr (heq.mono fun w h => congrArg (fun m : Measure E => m A) h)]
    exact hlaw A hA hf
  · intro A hA hf
    filter_upwards [hinf A hA hf,heq] with w hw hw'
    simpa [← hw'] using hw
  · intro i _ A hA hd
    apply (hind A hA hd).congr
    intro j
    filter_upwards [heq] with w hw
    exact congrArg (fun m : Measure E => m (A j)) hw
  · filter_upwards [hcounts,heq] with w hw hw'
    simpa [← hw'] using hw

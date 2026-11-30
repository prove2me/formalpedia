-- Prove2me | solution 1 for Kyprianou.Ch05.leftLimitVersionLiftProductFstV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:40:13.307639+00:00
-- url     : https://prove2.me/submissions/3443d237-7300-487a-8acb-1789b9662dde

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega Lambda : Type} [MeasurableSpace Omega] [MeasurableSpace Lambda]
    (P : Measure Omega) (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (Y Yleft : NNReal → Omega → ℝ) (hLeft : IsLeftLimitVersion P Y Yleft) :
    IsLeftLimitVersion (P.prod Q)
      (fun t (p : Omega × Lambda) => Y t p.1)
      (fun t (p : Omega × Lambda) => Yleft t p.1)  := by
  unfold IsLeftLimitVersion at hLeft ⊢
  have hp : MeasurePreserving Prod.fst (P.prod Q) P := measurePreserving_fst
  have h : ∀ᵐ w ∂((P.prod Q).map Prod.fst), ∀ t : NNReal, 0 < t →
      Tendsto (fun s => Y s w) (nhdsWithin t (Iio t)) (nhds (Yleft t w)) := by
    simpa only [hp.map_eq] using hLeft
  exact ae_of_ae_map measurable_fst.aemeasurable h

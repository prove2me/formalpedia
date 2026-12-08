-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.lower_exit_payoff_path_transport_small_chart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T08:25:55.836074+00:00
-- url     : https://prove2.me/submissions/cda67800-ec67-4ed7-9757-51e8f8c8133b

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} {Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    (P : Measure Ω) (κ : Ω → Z) (hκ : Measurable κ)
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Z → ℝ)
    (hpath : ∀ t w, Y t (κ w) = X t w)
    (q θ x : ℝ)
    (hpay : Measurable (Kyprianou.Ch08.StageB.downEsscherPayoff Y q θ x)) :
    (∫ p, Kyprianou.Ch08.StageB.downEsscherPayoff Y q θ x p ∂(P.map κ)) =
      ∫ w, Kyprianou.Ch08.StageB.downEsscherPayoff X q θ x w ∂P := by
  rw [integral_map hκ.aemeasurable hpay.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with w
  have H : Kyprianou.Ch08.tauMinus Y (-x) (κ w) =
      Kyprianou.Ch08.tauMinus X (-x) w := by
    unfold Kyprianou.Ch08.tauMinus
    simp only [hpath]
  unfold Kyprianou.Ch08.StageB.downEsscherPayoff
  rw [H]
  split <;> simp only [hpath]

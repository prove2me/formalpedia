-- Prove2me | solution 1 for MathlibGap.map_prod_eq_prod_of_ae_fibre
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-28T18:11:01.356534+00:00
-- url     : https://prove2.me/submissions/e1cb5c8d-6216-49ca-857a-162f48bd8703

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped Matrix

theorem solution {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (W : Measure γ) [IsFiniteMeasure W] {f : α × β → γ} {g : α × β → δ}
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ᵐ b ∂ν, μ.map (fun a => (f (a, b), g (a, b))) = W.prod (μ.map (fun a => g (a, b)))) :
    (μ.prod ν).map (fun p => (f p, g p)) = W.prod ((μ.prod ν).map g) := by
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  have hfg : Measurable fun p => (f p, g p) := hf.prodMk hg
  rw [Measure.map_apply hfg (hs.prod ht), Measure.map_apply hg ht,
    Measure.prod_apply_symm (hfg (hs.prod ht)), Measure.prod_apply_symm (hg ht),
    ← lintegral_const_mul' _ _ (measure_ne_top W s)]
  refine lintegral_congr_ae (h.mono fun b hb => ?_)
  have hfb : Measurable fun a => (f (a, b), g (a, b)) := hfg.comp measurable_prodMk_right
  have hgb : Measurable fun a => g (a, b) := hg.comp measurable_prodMk_right
  have := congrArg (fun m => m (s ×ˢ t)) hb
  simp only [Measure.prod_prod, Measure.map_apply hfb (hs.prod ht), Measure.map_apply hgb ht] at this
  exact this

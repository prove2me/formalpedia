-- Prove2me | solution 1 for Mata2024.Bridges.productMiddleSwap
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:43:23.782192+00:00
-- url     : https://prove2.me/submissions/f9e66d0f-7e9c-43a3-b683-d268c9d2ce26

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem solution {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    ((a.prod b).prod (c.prod d)).map (fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2))) =
      (a.prod c).prod (b.prod d) := by
  have E₁ := measurePreserving_prodAssoc a b (c.prod d)
  have E₂ := (MeasurePreserving.id a).prod
    (measurePreserving_prodAssoc b c d).symm
  have E₃ := (MeasurePreserving.id a).prod
    ((Measure.measurePreserving_swap (μ:=b) (ν:=c)).prod (MeasurePreserving.id d))
  have E₄ := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc c b d)
  have E₅ := (measurePreserving_prodAssoc a c (b.prod d)).symm
  exact (E₅.comp (E₄.comp (E₃.comp (E₂.comp E₁)))).map_eq

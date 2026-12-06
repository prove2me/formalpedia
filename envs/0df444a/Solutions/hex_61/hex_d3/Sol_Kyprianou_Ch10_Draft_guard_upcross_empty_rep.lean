-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_upcross_empty_rep
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T00:21:03.512094+00:00
-- url     : https://prove2.me/submissions/aef753b1-bb46-4db0-9097-dd9f8a7adc0b

import Definitions.hex_2b.hex_ea.Def_Kyprianou_Ch10_DraftSourceBundle_rep
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω)
      (a : Kyprianou.Ch10.Time) (ω : Ω) (h : ¬ (∃ t : Kyprianou.Ch10.Mass, t ≠ (⊤ : Kyprianou.Ch10.Mass) ∧
        0 < t ∧ (a : Kyprianou.Ch10.Mass) < Y.process t.toNNReal ω)),
      Kyprianou.Ch10.StageD.upcross Y a ω = (⊤ : Kyprianou.Ch10.Mass) := by
  intro Ω inst Y a ω h
  classical
  simp [Kyprianou.Ch10.StageD.upcross, h]

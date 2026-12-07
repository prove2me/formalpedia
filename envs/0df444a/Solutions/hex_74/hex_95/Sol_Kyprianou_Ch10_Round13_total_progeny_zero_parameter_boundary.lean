-- Prove2me | solution 1 for Kyprianou.Ch10.Round13.total_progeny_zero_parameter_boundary
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T23:30:20.491835+00:00
-- url     : https://prove2.me/submissions/95739f11-7bb7-4d72-a2b8-3bdcab87776f

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
-- CARD-PREAMBLE-END

/-- At the zero transform parameter the repaired total-progeny transform of
Corollary 10.9 is the probability of finite total progeny: the extended
exponential kernel at zero is the indicator of finite progeny, and the integral
of that indicator is the measure of the finite-progeny event. This is the
zero-parameter boundary that the obligation has to respect, and it is where the
extinction probability of Theorem 10.5 enters. -/
theorem solution :
    ∀ {Ω : Type} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω) (x : Kyprianou.Ch10.Time),
      Measurable (fun ω : Ω => Kyprianou.Ch10.Progeny.total Y.process ω) →
      (∫⁻ w, Kyprianou.Ch10.StageD.extendedProgenyLaplace 0
          (Kyprianou.Ch10.Progeny.total Y.process w) ∂ Y.law x) =
        (Y.law x) {ω | Kyprianou.Ch10.Progeny.total Y.process ω < (⊤ : Kyprianou.Ch10.Mass)} := by
  intro Ω _ Y x hm
  have hset : MeasurableSet {w : Ω | Kyprianou.Ch10.Progeny.total Y.process w = (⊤ : Kyprianou.Ch10.Mass)} :=
    (MeasurableSet.singleton (⊤ : Kyprianou.Ch10.Mass)).preimage hm
  have hcompl : MeasurableSet
      (Set.compl {w : Ω | Kyprianou.Ch10.Progeny.total Y.process w = (⊤ : Kyprianou.Ch10.Mass)}) :=
    hset.compl
  have hpoint : ∀ w : Ω,
      Kyprianou.Ch10.StageD.extendedProgenyLaplace 0
          (Kyprianou.Ch10.Progeny.total Y.process w) =
        Set.indicator
          (Set.compl {v : Ω | Kyprianou.Ch10.Progeny.total Y.process v = (⊤ : Kyprianou.Ch10.Mass)})
          (fun _ => (1 : Kyprianou.Ch10.Mass)) w := by
    intro w
    by_cases h : Kyprianou.Ch10.Progeny.total Y.process w = (⊤ : Kyprianou.Ch10.Mass)
    · have hmem : w ∉ Set.compl
          {v : Ω | Kyprianou.Ch10.Progeny.total Y.process v = (⊤ : Kyprianou.Ch10.Mass)} := by
        intro hmem
        exact absurd h hmem
      have hz : Set.indicator
          (Set.compl {v : Ω | Kyprianou.Ch10.Progeny.total Y.process v = (⊤ : Kyprianou.Ch10.Mass)})
          (fun _ => (1 : Kyprianou.Ch10.Mass)) w = 0 := by
        simp only [Set.indicator, if_neg hmem]
      rw [hz]
      simp [Kyprianou.Ch10.StageD.extendedProgenyLaplace, h]
    · have hmem : w ∈ Set.compl
          {v : Ω | Kyprianou.Ch10.Progeny.total Y.process v = (⊤ : Kyprianou.Ch10.Mass)} := by
        exact h
      have hone : Set.indicator
          (Set.compl {v : Ω | Kyprianou.Ch10.Progeny.total Y.process v = (⊤ : Kyprianou.Ch10.Mass)})
          (fun _ => (1 : Kyprianou.Ch10.Mass)) w = (1 : Kyprianou.Ch10.Mass) := by
        simp only [Set.indicator, if_pos hmem]
      rw [hone]
      simp [Kyprianou.Ch10.StageD.extendedProgenyLaplace, h]
  calc
    (∫⁻ w, Kyprianou.Ch10.StageD.extendedProgenyLaplace 0
        (Kyprianou.Ch10.Progeny.total Y.process w) ∂ Y.law x)
        = ∫⁻ w, Set.indicator
            (Set.compl
              {v : Ω | Kyprianou.Ch10.Progeny.total Y.process v = (⊤ : Kyprianou.Ch10.Mass)})
            (fun _ => (1 : Kyprianou.Ch10.Mass)) w ∂ Y.law x :=
          MeasureTheory.lintegral_congr hpoint
    _ = (Y.law x) (Set.compl
            {v : Ω | Kyprianou.Ch10.Progeny.total Y.process v = (⊤ : Kyprianou.Ch10.Mass)}) := by
          rw [MeasureTheory.lintegral_indicator_const hcompl]
          simp only [one_mul]
    _ = (Y.law x) {ω | Kyprianou.Ch10.Progeny.total Y.process ω < (⊤ : Kyprianou.Ch10.Mass)} := by
          rw [show (Set.compl
              {v : Ω | Kyprianou.Ch10.Progeny.total Y.process v = (⊤ : Kyprianou.Ch10.Mass)}) =
              {ω | Kyprianou.Ch10.Progeny.total Y.process ω < (⊤ : Kyprianou.Ch10.Mass)} from
            Set.ext (fun ω => by
              constructor
              · intro h
                exact lt_top_iff_ne_top.mpr h
              · intro h
                exact lt_top_iff_ne_top.mp h)]

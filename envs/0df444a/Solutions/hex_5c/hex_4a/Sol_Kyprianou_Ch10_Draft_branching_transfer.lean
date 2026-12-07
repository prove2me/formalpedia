-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.branching_transfer
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T03:10:51.266775+00:00
-- url     : https://prove2.me/submissions/df6133a0-2e8c-47b0-9485-0e229ff2f9f0

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

/-- F1 (Block F): branching transfers from `Y` to `Y'`. Hypotheses (explicit,
per CONVENTIONS.md): `hBr` (R1 hypothesis), `hlaw` (the construction sets
`Y'.law := Y.law`), and `hE` (the Block E statement: one measurable null set
per law containing the disagreement set). Fixed-time disagreement is null by
`hE`; the product side uses the null rectangle
`(N_x ×ˢ univ) ∪ (univ ×ˢ N_y)` under `(law x).prod (law y)`
(`Measure.prod_prod`). -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (Y Y' : Kyprianou.Ch10.CSBPRaw Ω)
    (hBr : Kyprianou.Ch10.HasBranching Y)
    (hlaw : ∀ x : Kyprianou.Ch10.Time, Y'.law x = Y.law x)
    (hE : ∀ x : Kyprianou.Ch10.Time,
      ∃ N : Set Ω, MeasurableSet N ∧ Y.law x N = 0 ∧
        {ω | ∃ t : Kyprianou.Ch10.Time, Y'.process t ω ≠ Y.process t ω} ⊆ N) :
    Kyprianou.Ch10.HasBranching Y' := by
  have ae_eq : ∀ (z : Kyprianou.Ch10.Time) (s : Kyprianou.Ch10.Time),
      ∀ᵐ ω ∂ Y.law z, Y'.process s ω = Y.process s ω := by
    intro z s
    obtain ⟨N, hNmeas, hN0, hNsub⟩ := hE z
    refine MeasureTheory.mem_ae_iff.mpr ?_
    rw [Set.compl_setOf]
    apply MeasureTheory.measure_mono_null _ hN0
    intro ω hω
    exact hNsub ⟨s, hω⟩
  intro t x y
  have htrans : ∀ z : Kyprianou.Ch10.Time,
      Kyprianou.Ch10.transition Y' t z = Kyprianou.Ch10.transition Y t z := by
    intro z
    show (Y'.law z).map (Y'.process t) = (Y.law z).map (Y.process t)
    rw [hlaw z]
    exact Measure.map_congr (ae_eq z t)
  have hprod : ((Y'.law x).prod (Y'.law y)).map
        (fun z : Ω × Ω => Y'.process t z.1 + Y'.process t z.2) =
      ((Y.law x).prod (Y.law y)).map
        (fun z : Ω × Ω => Y.process t z.1 + Y.process t z.2) := by
    rw [hlaw x, hlaw y]
    apply Measure.map_congr
    obtain ⟨Nx, hNxmeas, hNx0, hNxsub⟩ := hE x
    obtain ⟨Ny, hNymeas, hNy0, hNysub⟩ := hE y
    haveI hprobx : IsProbabilityMeasure (Y.law x) := Y.probability x
    haveI hproby : IsProbabilityMeasure (Y.law y) := Y.probability y
    have hR0 : ((Y.law x).prod (Y.law y))
        ((Nx ×ˢ Set.univ) ∪ (Set.univ ×ˢ Ny)) = 0 := by
      apply MeasureTheory.measure_union_null
      · rw [MeasureTheory.Measure.prod_prod Nx Set.univ]
        simp [hNx0]
      · rw [MeasureTheory.Measure.prod_prod Set.univ Ny]
        simp [hNy0]
    refine MeasureTheory.mem_ae_iff.mpr ?_
    rw [Set.compl_setOf]
    apply MeasureTheory.measure_mono_null _ hR0
    intro z hz
    by_cases h1 : Y'.process t z.1 = Y.process t z.1
    · by_cases h2 : Y'.process t z.2 = Y.process t z.2
      · exact (hz (by simp only [h1, h2])).elim
      · exact Set.mem_union_right _ ⟨Set.mem_univ _, hNysub ⟨t, h2⟩⟩
    · exact Set.mem_union_left _ ⟨hNxsub ⟨t, h1⟩, Set.mem_univ _⟩
  show Kyprianou.Ch10.transition Y' t (x + y) =
    ((Y'.law x).prod (Y'.law y)).map
      (fun z : Ω × Ω => Y'.process t z.1 + Y'.process t z.2)
  rw [htrans, hprod]
  exact hBr t x y

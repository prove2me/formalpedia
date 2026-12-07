-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.disagreement_subset_null
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T02:59:40.110042+00:00
-- url     : https://prove2.me/submissions/e9e70888-696c-4539-9739-46fdeec0e679

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

/-- E2 (Block E): the disagreement set `D = {ω | ∃ t, Y'.process t ω ≠
Y.process t ω}` is contained in the same measurable null set `N_x` per law.
Hypotheses (explicit, per CONVENTIONS.md): `hCad` (R1 hypothesis) and `hAgree`
— the D-block content of B1+C1+D2, i.e. on every cadlag path the modification
agrees with the original path at every time. `S`-Borel (`hS`) is not needed
here: `Y'` is taken as a `CSBPRaw` (so D2 measurability is a structure field)
and `hAgree` is exactly what B1+C1 provide; the assembly discharges `hAgree`
from C1+B1. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (Y Y' : Kyprianou.Ch10.CSBPRaw Ω)
    (hCad : Kyprianou.Ch10.StageDPathwise.HasAlmostSureCadlag Y)
    (hAgree : ∀ ω : Ω,
      ProbabilityTheory.IsCadlag (fun t => Y.process t ω) →
      ∀ t : Kyprianou.Ch10.Time, Y'.process t ω = Y.process t ω)
    (x : Kyprianou.Ch10.Time) :
    ∃ N : Set Ω, MeasurableSet N ∧ Y.law x N = 0 ∧
      {ω | ∃ t : Kyprianou.Ch10.Time, Y'.process t ω ≠ Y.process t ω} ⊆ N := by
  obtain ⟨hR, hL⟩ := hCad
  have hnull₁ : (Y.law x)
      {ω | ¬ ∀ t : Kyprianou.Ch10.Time,
        Tendsto (fun s : Kyprianou.Ch10.Time => Y.process s ω)
          (nhdsWithin t (Set.Ici t)) (nhds (Y.process t ω))} = 0 := by
    have h := MeasureTheory.mem_ae_iff.mp (hR x)
    rwa [Set.compl_setOf] at h
  have hnull₂ : (Y.law x)
      {ω | ¬ ∀ t : Kyprianou.Ch10.Time, 0 < t →
        ∃ l : Kyprianou.Ch10.Mass,
          Tendsto (fun s : Kyprianou.Ch10.Time => Y.process s ω)
            (nhdsWithin t (Set.Iio t)) (nhds l)} = 0 := by
    have h := MeasureTheory.mem_ae_iff.mp (hL x)
    rwa [Set.compl_setOf] at h
  obtain ⟨N₁, hN₁sub, hN₁meas, hN₁0⟩ :=
    MeasureTheory.exists_measurable_superset_of_null hnull₁
  obtain ⟨N₂, hN₂sub, hN₂meas, hN₂0⟩ :=
    MeasureTheory.exists_measurable_superset_of_null hnull₂
  refine ⟨N₁ ∪ N₂, hN₁meas.union hN₂meas,
    MeasureTheory.measure_union_null hN₁0 hN₂0, ?_⟩
  intro ω hω
  by_contra hωN
  obtain ⟨t, ht⟩ := hω
  have hP₁ : ∀ s : Kyprianou.Ch10.Time,
      Tendsto (fun r : Kyprianou.Ch10.Time => Y.process r ω)
        (nhdsWithin s (Set.Ici s)) (nhds (Y.process s ω)) := by
    intro s
    by_contra hcon
    exact hωN (Set.mem_union_left N₂
      (hN₁sub (fun hall => hcon (hall s))))
  have hP₂ : ∀ s : Kyprianou.Ch10.Time, 0 < s →
      ∃ l : Kyprianou.Ch10.Mass,
        Tendsto (fun r : Kyprianou.Ch10.Time => Y.process r ω)
          (nhdsWithin s (Set.Iio s)) (nhds l) := by
    intro s hs
    by_contra hcon
    exact hωN (Set.mem_union_right N₁
      (hN₂sub (fun hall => hcon (hall s hs))))
  have hCadlag : ProbabilityTheory.IsCadlag (fun s => Y.process s ω) := by
    intro s
    refine ⟨hP₁ s, ?_⟩
    by_cases hs : s = 0
    · subst hs
      refine ⟨0, ?_⟩
      have hIio : Set.Iio (0 : Kyprianou.Ch10.Time) = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro y hy
        exact absurd hy (by simp)
      rw [hIio, nhdsWithin_empty]
      exact tendsto_bot
    · exact hP₂ s (lt_of_le_of_ne (show (0 : Kyprianou.Ch10.Time) ≤ s from zero_le) (Ne.symm hs))
  exact ht (hAgree ω hCadlag t)

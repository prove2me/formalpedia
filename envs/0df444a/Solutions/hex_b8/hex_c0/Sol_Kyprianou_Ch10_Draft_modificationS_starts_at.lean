-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.modificationS_starts_at
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T07:32:25.227486+00:00
-- url     : https://prove2.me/submissions/ee3fb0bf-0cfc-40c7-8083-05333cae1f85

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_d4.hex_4d.Def_Kyprianou_Ch10_Draft_SkeletonExtS
import Theorems.hex_fb.hex_85.Thm_Kyprianou_Ch10_Draft_cadlagSkeleton_borel
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Classical
open Kyprianou.Ch10 Kyprianou.Ch10.Draft

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (Y : Kyprianou.Ch10.CSBPRaw Ω)
    (hE : ∀ x : Kyprianou.Ch10.Time, ∃ N : Set Ω, MeasurableSet N ∧ Y.law x N = 0 ∧ Kyprianou.Ch10.Draft.disagreeSetS Y ⊆ N)
    (x : Kyprianou.Ch10.Time) :
    Y.law x {ω | Kyprianou.Ch10.Draft.modProcessS Y 0 ω = (x : Kyprianou.Ch10.Mass)} = 1 := by
  have hS : MeasurableSet {a | Kyprianou.Ch10.Draft.cadlagSkeleton a} :=
    Kyprianou.Ch10.Draft.cadlagSkeleton_borel.2
  haveI := Y.probability x
  obtain ⟨N, _hNmeas, hN0, hNsub⟩ := hE x
  have hmeas : Measurable (fun ω => modProcessS Y 0 ω) := by
    have hΦ : Measurable (skeletonS Y) := by
      apply measurable_pi_lambda
      intro q
      exact Y.measurable_coordinate q
    have hSet : MeasurableSet {ω | cadlagSkeleton (skeletonS Y ω)} := hS.preimage hΦ
    have hext : Measurable (fun ω => extS 0 (skeletonS Y ω)) := by
      show Measurable (fun ω => liminf (fun n => skeletonS Y ω (ratSeqS 0 n)) atTop)
      apply Measurable.liminf
      intro n
      exact (measurable_pi_apply (ratSeqS 0 n)).comp hΦ
    show Measurable (fun ω => if cadlagSkeleton (skeletonS Y ω) then extS 0 (skeletonS Y ω) else 0)
    exact Measurable.ite hSet hext measurable_const
  have hB : MeasurableSet {ω | modProcessS Y 0 ω = (x : Mass)} :=
    hmeas (measurableSet_singleton (x : Mass))
  have hA : MeasurableSet {ω | Y.process 0 ω = (x : Mass)} :=
    (Y.measurable_coordinate 0) (measurableSet_singleton (x : Mass))
  have hA1 : Y.law x {ω | Y.process 0 ω = (x : Mass)} = 1 := Y.starts_at x
  have hsub : {ω | modProcessS Y 0 ω = (x : Mass)}ᶜ ⊆
      {ω | Y.process 0 ω = (x : Mass)}ᶜ ∪ N := by
    intro ω hω
    have hω' : modProcessS Y 0 ω ≠ (x : Mass) := hω
    by_cases hAω : Y.process 0 ω = (x : Mass)
    · right
      apply hNsub
      exact ⟨0, fun heq => hω' (heq.trans hAω)⟩
    · left
      exact hAω
  have hAc0 : Y.law x {ω | Y.process 0 ω = (x : Mass)}ᶜ = 0 := by
    rw [measure_compl hA (measure_ne_top _ _), hA1, measure_univ, tsub_self]
  have hBc0 : Y.law x {ω | modProcessS Y 0 ω = (x : Mass)}ᶜ = 0 := by
    apply le_antisymm _ zero_le
    calc Y.law x {ω | modProcessS Y 0 ω = (x : Mass)}ᶜ
        ≤ Y.law x ({ω | Y.process 0 ω = (x : Mass)}ᶜ ∪ N) := measure_mono hsub
      _ ≤ Y.law x {ω | Y.process 0 ω = (x : Mass)}ᶜ + Y.law x N :=
          measure_union_le _ _
      _ = 0 := by rw [hAc0, hN0, add_zero]
  have h := measure_add_measure_compl (μ := Y.law x) hB
  rw [hBc0, measure_univ, add_zero] at h
  exact h

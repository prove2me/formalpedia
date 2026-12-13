-- Prove2me | solution 1 for RefractedLevy2010.Bridges.finiteRuinAtBoundary
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:40:26.209311+00:00
-- url     : https://prove2.me/submissions/f5f0e4aa-cd77-47a4-b502-03b8d92b88e2

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hr : ∀ t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (h0 : 0 ≤ U 0 ω) (t : ℝ≥0) (hL : lower U 0 ω = (t : ℝ≥0∞)) :
    U t ω ≤ 0 ∧ (U t ω < 0 → 0 < t) := by
  refine ⟨?_,?_⟩
  · by_contra! H
    have HN := (hr t).tendsto (Ioi_mem_nhds H)
    obtain ⟨u,hu,hslice⟩ := (nhdsGE_basis t).mem_iff.mp HN
    have hLt : lower U 0 ω < (u : ℝ≥0∞) := by rwa [hL,ENNReal.coe_lt_coe]
    obtain ⟨s,hs⟩ : ∃ s : ℝ≥0, (⨅ (_ : 0 < s ∧ U s ω < 0), (s : ℝ≥0∞)) < (u : ℝ≥0∞) :=
      iInf_lt_iff.mp hLt
    obtain ⟨hsBelow,hsu⟩ := iInf_lt_iff.mp hs
    have hts : t ≤ s := by
      apply ENNReal.coe_le_coe.mp
      rw [← hL]
      exact (iInf_le _ s).trans (iInf_le _ hsBelow)
    exact hsBelow.2.not_ge (hslice ⟨hts,ENNReal.coe_lt_coe.mp hsu⟩).le
  · intro hn
    by_contra! ht
    have he : t = 0 := le_antisymm ht zero_le
    rw [he] at hn
    exact hn.not_ge h0
